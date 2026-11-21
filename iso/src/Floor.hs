-- | Run a combinator program on the given state or, if none is supplied,
-- on each basis input. The interpreter expands @count@ and @while@ into
-- core operations and assigns each subprogram its input and output types.
-- Isos and isometries act on state vectors. A channel acts on the density
-- matrix formed from the input vector.
--
-- Closing a trace removes one return coordinate at a time from the matrix
-- (paper: sec:eliminate). For a channel, elimination acts on the exit and
-- return blocks of the superoperator (paper: sec:effects).
module Floor (IsoLookup, runFloor, runLegacyFloor) where

import Columns (checkTraceColumns)
import Control.Monad (foldM, unless, when)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, put)
import qualified Data.Complex as C
import Data.List (dropWhileEnd, intercalate)
import qualified Data.Map.Strict as Map
import Data.Matrix (Matrix)
import qualified Data.Matrix as M
import Numeric (showFFloat)
import Syntax

type Cx = C.Complex Double

-- Look up a defined iso's input type, output type and matrix. Column j is the
-- image of input basis value j. True requests the open body of a named loop,
-- which only Run.runFloor supplies. The finite frontend refuses that request
-- and keeps the named map.
type IsoLookup = Bool -> Iso -> Result (BaseType, BaseType, Matrix Cx)

-- Return a combinator-evaluation refusal with its component name.
refuse :: String -> Result a
refuse msg = Left ("Floor: " ++ msg)

-- >>> refuse "the program is empty" :: Result ()
-- Left "Floor: the program is empty"

-- Types

-- The counter type [K] = Unit + (Unit + ... + Unit), K summands; Fin 2 is Qubit.
finType :: Int -> BaseType
finType k
  | k <= 1 = BTyUnit
  | otherwise = BTySum BTyUnit (finType (k - 1))

-- >>> finType 1
-- Unit
-- >>> finType 2
-- (Unit + Unit)
-- >>> finType 3
-- (Unit + (Unit + Unit))

-- The number of summands of a counter type, if the type is one.
finSize :: BaseType -> Maybe Int
finSize BTyUnit = Just 1
finSize (BTySum BTyUnit t) = (+ 1) <$> finSize t
finSize _ = Nothing

-- >>> finSize BTyUnit
-- Just 1
-- >>> finSize (finType 8)
-- Just 8
-- >>> finSize (BTySum (finType 2) BTyUnit)
-- Nothing

-- Print a finite type, abbreviating qubits and finite counter types.
showType :: BaseType -> String
showType ty = case finSize ty of
  Just 2 -> "Qubit"
  Just n | n > 2 -> "Fin " ++ show n
  _ -> case ty of
    BTyZero -> "0"
    BTyUnit -> "Unit"
    BTySum a b -> "(" ++ showType a ++ " + " ++ showType b ++ ")"
    BTyProd a b -> "(" ++ showType a ++ " x " ++ showType b ++ ")"
    _ -> show ty

-- >>> showType BTyUnit
-- "Unit"
-- >>> showType (finType 2)
-- "Qubit"
-- >>> showType (BTyProd (finType 2) (finType 8))
-- "(Qubit x Fin 8)"
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> showType (BTySum qubit BTyUnit)
-- "(Qubit + Unit)"

-- The number of closed values of a finite type.
valueCount :: BaseType -> Result Int
valueCount ty = do
  n <- cardinality ty
  if n <= toInteger (maxBound :: Int)
    then return (fromInteger n)
    else refuse "the finite type has too many basis values for a machine index"
  where
    -- Count basis values with Integer arithmetic before choosing a machine index.
    cardinality BTyZero = return 0
    cardinality BTyUnit = return 1
    cardinality (BTySum a b) = (+) <$> cardinality a <*> cardinality b
    cardinality (BTyProd a b) = (*) <$> cardinality a <*> cardinality b
    cardinality t = refuse ("the type " ++ showType t ++ " is not a finite type")

-- >>> valueCount BTyUnit
-- Right 1
-- >>> valueCount (BTyProd qubit (finType 3))
-- Right 6
-- >>> valueCount BTyInt
-- Left "Floor: the type Int is not a finite type"

-- The position of a closed value in the enumeration of its type (left values
-- first, pairs in lexicographic order).  An integer k names the k-th value of a
-- counter type, so 0 and 1 are the values of a qubit.
valueIndex :: BaseType -> Value -> Result Int
valueIndex ty (ValAnn v annotation)
  | ty == annotation = valueIndex ty v
  | otherwise = refuse ("the value annotation " ++ showType annotation ++ " differs from the expected type " ++ showType ty)
valueIndex ty (ValInt k) | Just n <- finSize ty, k >= 0, k < n = return k
valueIndex BTyUnit ValUnit = return 0
valueIndex (BTySum a _) (ValLInj v) = valueIndex a v
valueIndex (BTySum a b) (ValRInj v) = (+) <$> valueCount a <*> valueIndex b v
valueIndex (BTyProd a b) (ValPair u v) = do
  iu <- valueIndex a u
  iv <- valueIndex b v
  nb <- valueCount b
  return (iu * nb + iv)
valueIndex ty v = refuse ("the value " ++ show v ++ " is not a closed value of type " ++ showType ty)

-- >>> valueIndex qubit (ValInt 1)
-- Right 1
-- >>> valueIndex qubit (ValRInj ValUnit)
-- Right 1
-- >>> let qubitTimesQubit = BTyProd qubit qubit
-- >>> valueIndex qubitTimesQubit (ValPair (ValInt 1) (ValInt 0))
-- Right 2
-- >>> valueIndex qubit (ValInt 2)
-- Left "Floor: the value 2 is not a closed value of type Qubit"

-- The names of the closed values of a type, in enumeration order.
basisLabels :: BaseType -> [String]
basisLabels ty = case (finSize ty, ty) of
  (_, BTyZero) -> []
  (Just n, _) | n >= 2 -> map show [0 .. n - 1]
  (_, BTySum a b) -> map (("left " ++) . arg) (basisLabels a) ++ map (("right " ++) . arg) (basisLabels b)
  (_, BTyProd a b) -> ["<" ++ l ++ ", " ++ r ++ ">" | l <- basisLabels a, r <- basisLabels b]
  _ -> ["unit"]
  -- Group a printed tag payload when its text needs parentheses.
  where arg s = if ' ' `elem` s && take 1 s /= "<" then "(" ++ s ++ ")" else s

-- >>> basisLabels BTyUnit
-- ["unit"]
-- >>> basisLabels qubit
-- ["0","1"]
-- >>> basisLabels (BTySum qubit BTyUnit)
-- ["left 0","left 1","right unit"]
-- >>> basisLabels qubitTimesQubit
-- ["<0, 0>","<0, 1>","<1, 0>","<1, 1>"]

-- Sugar

-- Expand count, while and measure into allocation, trace, copying and hiding.
-- The finite frontend keeps a name's declared map. Only the lookup of
-- Run.runFloor may reopen the body of a named closed loop.
desugar :: IsoLookup -> Flow -> Result Flow
desugar = desugarWith whileTerm

-- Expand derived operations using the selected translation of a measured loop.
desugarWith :: (Flow -> Flow) -> IsoLookup -> Flow -> Result Flow
desugarWith whileCore look flow = case flow of
  FlCount k f
    | k < 1 -> refuse ("count needs a counter of at least one value, given " ++ show k)
    | otherwise -> countTerm k <$> asBody f
  FlWhile f -> whileCore <$> asBody f
  FlPrim PMeasure -> return measureTerm
  FlSeq f g -> FlSeq <$> go f <*> go g
  FlSum f g -> FlSum <$> go f <*> go g
  FlTensor f g -> FlTensor <$> go f <*> go g
  FlTrace f -> FlTrace <$> go f
  FlArr f -> FlArr <$> go f
  FlLift f -> FlLift <$> go f
  FlHide f -> FlHide <$> go f
  FlDagger f -> FlDagger <$> go f
  _ -> return flow
  where
    go = desugarWith whileCore look
    -- Keep the name unless the lookup offers a legacy open body.
    asBody f@(FlIso x) = return (either (const f) (const (FlBody x)) (look True (IsoVar x)))
    asBody f = go f

-- >>> let noIsos = \_ x -> Left ("no iso " ++ show x)
-- >>> desugar noIsos (FlPrim PMeasure)
-- Right clone ; discard
-- >>> desugar noIsos (FlCount 0 (FlIso "f"))
-- Left "Floor: count needs a counter of at least one value, given 0"
-- >>> desugar noIsos (FlWhile (FlIso "flip"))
-- Right trace (flip ; uniti + uniti ; factor ; (clone ; discard) * id ; dist ; unite + unite)
-- >>> let flipLookup = \_ _ -> Right (qubit, qubit, M.fromLists [[0, 1], [1, 0]])
-- >>> desugar flipLookup (FlWhile (FlIso "flip"))
-- Right trace (body flip ; uniti + uniti ; factor ; (clone ; discard) * id ; dist ; unite + unite)

-- Basis measurement copies a value and hides its copy (paper: sec:effects).
measureTerm :: Flow
measureTerm = FlSeq (FlPrim PClone) (FlPrim PDiscard)

-- >>> measureTerm
-- clone ; discard

-- count K f = alloc 0 ; trace (factor ; (f * id) ; dist ; (id + (id * succ K))):
-- the counter, allocated at 0 beside the data, advances on the loop-back summand.
countTerm :: Int -> Flow -> Flow
countTerm k f =
  FlSeq (FlPrim (PAlloc (ValInt 0)))
        (FlTrace (seqs [FlPrim PFactor, FlTensor f (FlPrim PId), FlPrim PDist,
                        FlSum (FlPrim PId) (FlTensor (FlPrim PId) (FlPrim (PSucc k)))]))

-- >>> countTerm 8 (FlBody "rus")
-- alloc 0 ; trace (factor ; body rus * id ; dist ; id + (id * (succ 8)))

-- while f = trace (f ; (uniti + uniti) ; factor ; (measure * id) ; dist ; (unite + unite)):
-- the guard, the tag of the sum, is measured after every round.
whileTerm :: Flow -> Flow
whileTerm f =
  FlTrace (seqs [f, FlSum (FlPrim PUnitI) (FlPrim PUnitI), FlPrim PFactor,
                 FlTensor measureTerm (FlPrim PId), FlPrim PDist,
                 FlSum (FlPrim PUnitE) (FlPrim PUnitE)])

-- >>> whileTerm (FlBody "flip")
-- trace (body flip ; uniti + uniti ; factor ; (clone ; discard) * id ; dist ; unite + unite)

-- A tag can also be measured when the summands have different types.
-- Copy just the tag to a fresh bit and then discard that bit.
taggedWhileTerm :: Flow -> Flow
taggedWhileTerm f =
  FlTrace (seqs [f, FlPrim (PAlloc (ValInt 0)), FlPrim PDist,
                 FlSum (FlPrim PId) (FlTensor (FlPrim PId) (FlPrim (PSucc 2))),
                 FlPrim PFactor, FlPrim PDiscard])

-- >>> taggedWhileTerm (FlIso "cycle3")
-- trace (cycle3 ; alloc 0 ; dist ; id + (id * (succ 2)) ; factor ; discard)

-- Compose a list of combinator programs, using identity for the empty list.
seqs :: [Flow] -> Flow
seqs [] = FlPrim PId
seqs [f] = f
seqs (f:fs) = FlSeq f (seqs fs)

-- >>> seqs []
-- id
-- >>> seqs [FlIso "X"]
-- X
-- >>> seqs [FlIso "X", FlIso "Y", FlIso "Z"]
-- X ; Y ; Z

-- Typing

data Level = Unitary | Isometry | Channel
  deriving (Eq, Ord, Show)

-- >>> [Unitary, Isometry, Channel]
-- [Unitary,Isometry,Channel]
-- >>> maximum [Unitary, Channel, Isometry]
-- Channel

-- A typed node: input type, output type, kind of map and subprogram.
data Ann = Ann BaseType BaseType Level Node

data Node =
  NIso (Matrix Cx)
  | NPrim Prim
  | NSeq Ann Ann
  | NSum Ann Ann
  | NTensor Ann Ann
  | NTrace Ann
  | NArr Ann
  | NLift Ann
  | NHide Ann
  | NDagger Ann

-- Print the arrow for a reversible iso, isometry or channel.
arrowOf :: Level -> String
arrowOf Unitary = "<->"
arrowOf Isometry = ">->"
arrowOf Channel = "~>"

-- >>> map arrowOf [Unitary, Isometry, Channel]
-- ["<->",">->","~>"]

-- Unification variables are the type variables whose name starts with '?'.
type Subst = Map.Map String BaseType
type Infer a = StateT (Int, Subst) (Either String) a

-- Create a new type variable for an unresolved combinator boundary.
fresh :: Infer BaseType
fresh = do
  (n, s) <- get
  put (n + 1, s)
  return (BTyVar ('?' : show n))

-- >>> evalStateT (fresh >> fresh) (0, Map.empty)
-- Right ?1

-- Replace solved type variables throughout a sum or product type.
zonk :: Subst -> BaseType -> BaseType
zonk s ty = case ty of
  BTyVar v | Just t <- Map.lookup v s -> zonk s t
  BTySum a b -> BTySum (zonk s a) (zonk s b)
  BTyProd a b -> BTyProd (zonk s a) (zonk s b)
  _ -> ty

-- >>> zonk Map.empty (BTyVar "?0")
-- ?0
-- >>> zonk (Map.fromList [("?0", BTyUnit)]) (BTySum (BTyVar "?0") (BTyVar "?1"))
-- (Unit + ?1)

-- Test whether a type variable occurs inside a sum or product type.
occurs :: String -> BaseType -> Bool
occurs v ty = case ty of
  BTyVar w -> v == w
  BTySum a b -> occurs v a || occurs v b
  BTyProd a b -> occurs v a || occurs v b
  _ -> False

-- >>> occurs "?0" BTyUnit
-- False
-- >>> occurs "?0" (BTySum BTyUnit (BTyVar "?0"))
-- True

-- Match two type structures, recording solutions for unresolved type variables.
unify :: BaseType -> BaseType -> Infer ()
unify t1 t2 = do
  (_, s) <- get
  case (zonk s t1, zonk s t2) of
    (BTyVar v@('?':_), t) -> bind v t
    (t, BTyVar v@('?':_)) -> bind v t
    (BTySum a b, BTySum c d) -> unify a c >> unify b d
    (BTyProd a b, BTyProd c d) -> unify a c >> unify b d
    (a, b) -> unless (a == b) $
      lift (refuse ("cannot match " ++ showType a ++ " with " ++ showType b))

-- >>> evalStateT (unify (BTyVar "?0") qubit >> get) (0, Map.empty)
-- Right (0,fromList [("?0",(Unit + Unit))])
-- >>> evalStateT (unify BTyUnit qubit) (0, Map.empty)
-- Left "Floor: cannot match Unit with Qubit"

-- Solve a type variable, refusing a solution that contains that same variable.
bind :: String -> BaseType -> Infer ()
bind v t
  | t == BTyVar v = return ()
  | occurs v t = lift (refuse ("a type would contain itself: " ++ v ++ " in " ++ showType t))
  | otherwise = do
      (n, s) <- get
      put (n, Map.insert v t s)

-- >>> evalStateT (bind "?0" BTyUnit >> get) (0, Map.empty)
-- Right (0,fromList [("?0",Unit)])
-- >>> evalStateT (bind "?0" (BTySum BTyUnit (BTyVar "?0"))) (0, Map.empty)
-- Left "Floor: a type would contain itself: ?0 in (Unit + ?0)"

-- Infer each combinator's domain, codomain and kind of map.
infer :: IsoLookup -> Flow -> Infer Ann
infer look flow = case flow of
  FlIso x -> isoAnn (look False (IsoVar x))
  FlSource iso -> isoAnn (look False iso)
  FlBody x -> isoAnn (look True (IsoVar x))
  FlPrim p -> primAnn p
  FlArr f -> do
    af@(Ann a b l _) <- infer look f
    case l of
      Unitary -> return (Ann a b Isometry (NArr af))
      Isometry -> return (Ann a b Channel (NArr af))
      Channel -> lift (refuse "arr expects a reversible iso or an isometry")
  FlLift f -> do
    af@(Ann ad b l _) <- infer look f
    unless (l == Unitary) $ lift (refuse "lift expects a reversible iso")
    a <- fresh
    d <- fresh
    unify ad (BTySum a d)
    return (Ann a b Isometry (NLift af))
  FlHide f -> do
    af@(Ann a bg l _) <- infer look f
    unless (l == Isometry) $ lift (refuse "hide expects an isometry; embed an iso with arr")
    b <- fresh
    g <- fresh
    unify bg (BTyProd b g)
    return (Ann a b Channel (NHide af))
  FlDagger f -> do
    af@(Ann a b l _) <- infer look f
    unless (l == Unitary) $ lift (refuse "dagger expects a reversible iso")
    return (Ann b a Unitary (NDagger af))
  FlSeq f g -> do
    af@(Ann a b lf _) <- infer look f
    ag@(Ann b' c lg _) <- infer look g
    unify b b'
    return (Ann a c (max lf lg) (NSeq af ag))
  FlSum f g -> do
    af@(Ann a b lf _) <- infer look f
    ag@(Ann c d lg _) <- infer look g
    -- refusal: a sum of channels (the summands' cross terms have no meaning there)
    when (max lf lg == Channel) $
      lift (refuse ("a coherent sum requires reversible isos or isometries: " ++ show flow))
    return (Ann (BTySum a c) (BTySum b d) (max lf lg) (NSum af ag))
  FlTensor f g -> do
    af@(Ann a b lf _) <- infer look f
    ag@(Ann c d lg _) <- infer look g
    return (Ann (BTyProd a c) (BTyProd b d) (max lf lg) (NTensor af ag))
  FlTrace f -> do
    af@(Ann ac bc l _) <- infer look f
    a <- fresh
    b <- fresh
    c <- fresh
    unify ac (BTySum a c)
    unify bc (BTySum b c)
    return (Ann a b l (NTrace af))
  _ -> lift (refuse ("sugar left after desugaring: " ++ show flow))

-- >>> let signatureOf = \(Ann a b l _) -> (a, b, l)
-- >>> signatureOf <$> evalStateT (infer noIsos (FlPrim PSwap)) (0, Map.empty)
-- Right ((?0 x ?1),(?1 x ?0),Unitary)
-- >>> signatureOf <$> evalStateT (infer noIsos (FlSum (FlPrim PId) (FlPrim PDiscard))) (0, Map.empty)
-- Left "Floor: a coherent sum requires reversible isos or isometries: id + discard"
-- >>> signatureOf <$> evalStateT (infer flipLookup (FlTrace (FlIso "X"))) (0, Map.empty)
-- Right (?0,?1,Unitary)
-- >>> signatureOf <$> evalStateT (infer noIsos (FlTrace (FlSum (FlPrim (PAlloc (ValInt 0))) (FlPrim PId)))) (0, Map.empty)
-- Right (?6,?7,Isometry)

-- Make a typed reversible node from a checked iso matrix.
isoAnn :: Result (BaseType, BaseType, Matrix Cx) -> Infer Ann
isoAnn r = do
  (a, b, m) <- lift r
  return (Ann a b Unitary (NIso m))

-- >>> signatureOf <$> evalStateT (isoAnn (Right (qubit, qubit, M.identity 2))) (0, Map.empty)
-- Right ((Unit + Unit),(Unit + Unit),Unitary)

-- Give a primitive its input and output type structure and kind of map.
primAnn :: Prim -> Infer Ann
primAnn p = do
  a <- fresh
  b <- fresh
  c <- fresh
  -- Attach the current primitive to its boundary types and kind of map.
  let node d e l = return (Ann d e l (NPrim p))
  case p of
    PId -> node a a Unitary
    PSwap -> node (BTyProd a b) (BTyProd b a) Unitary
    PAssocL -> node (BTyProd a (BTyProd b c)) (BTyProd (BTyProd a b) c) Unitary
    PAssocR -> node (BTyProd (BTyProd a b) c) (BTyProd a (BTyProd b c)) Unitary
    PDist -> node (BTyProd (BTySum a b) c) (BTySum (BTyProd a c) (BTyProd b c)) Unitary
    PFactor -> node (BTySum (BTyProd a c) (BTyProd b c)) (BTyProd (BTySum a b) c) Unitary
    PUnitE -> node (BTyProd BTyUnit a) a Unitary
    PUnitI -> node a (BTyProd BTyUnit a) Unitary
    PSucc k | k < 1 -> lift (refuse ("succ needs at least one value, given " ++ show k))
            | otherwise -> node (finType k) (finType k) Unitary
    PAlloc _ -> node a (BTyProd a b) Isometry
    PClone -> node a (BTyProd a a) Isometry
    PDiscard -> node (BTyProd a b) a Channel
    PMeasure -> node a a Channel

-- >>> signatureOf <$> evalStateT (primAnn PDist) (0, Map.empty)
-- Right (((?0 + ?1) x ?2),((?0 x ?2) + (?1 x ?2)),Unitary)
-- >>> signatureOf <$> evalStateT (primAnn PDiscard) (0, Map.empty)
-- Right ((?0 x ?1),?0,Channel)
-- >>> signatureOf <$> evalStateT (primAnn (PSucc 0)) (0, Map.empty)
-- Left "Floor: succ needs at least one value, given 0"

-- Resolve every node and check its closed types and primitive parameters.
closeAnn :: Subst -> Ann -> Result Ann
closeAnn s (Ann a b l node) = do
  let a' = zonk s a
  let b' = zonk s b
  when (open a' || open b') $
    refuse ("the program does not determine the type " ++ showType a' ++ " " ++ arrowOf l ++ " " ++ showType b')
  _ <- valueCount a'
  _ <- valueCount b'
  node' <- case node of
    NPrim p@(PAlloc v) -> case b' of
      BTyProd _ factor -> do
        _ <- valueIndex factor v
        return (NPrim p)
      _ -> refuse "alloc requires a tensor output"
    NSeq f g -> NSeq <$> closeAnn s f <*> closeAnn s g
    NSum f g -> NSum <$> closeAnn s f <*> closeAnn s g
    NTensor f g -> NTensor <$> closeAnn s f <*> closeAnn s g
    NTrace f -> NTrace <$> closeAnn s f
    NArr f -> NArr <$> closeAnn s f
    NLift f -> NLift <$> closeAnn s f
    NHide f -> do
      f'@(Ann _ output _ _) <- closeAnn s f
      case output of
        BTyProd _ g -> do
          ng <- valueCount g
          when (ng == 0) $ refuse "hide requires an inhabited hidden type"
          return (NHide f')
        _ -> refuse "hide requires a tensor output"
    NDagger f -> NDagger <$> closeAnn s f
    _ -> return node
  return (Ann a' b' l node')

-- >>> signatureOf <$> closeAnn (Map.fromList [("?0", BTyUnit)]) (Ann (BTyVar "?0") (BTyVar "?0") Unitary (NPrim PId))
-- Right (Unit,Unit,Unitary)
-- >>> signatureOf <$> closeAnn Map.empty (Ann (BTyVar "?0") (BTyVar "?0") Unitary (NPrim PId))
-- Left "Floor: the program does not determine the type ?0 <-> ?0"

-- Does a type still hold a unification variable?
open :: BaseType -> Bool
open ty = case ty of
  BTyVar ('?':_) -> True
  BTySum a b -> open a || open b
  BTyProd a b -> open a || open b
  _ -> False

-- >>> open (BTyVar "?3")
-- True
-- >>> open (BTyVar "a")
-- False
-- >>> open (BTySum BTyUnit (BTyVar "?0"))
-- True

-- Infer a combinator program and substitute all solved boundary types.
typeFlow :: IsoLookup -> Flow -> Result Ann
typeFlow look flow = evalStateT run (0, Map.empty) where
  -- Infer once, then substitute the collected type-variable solutions.
  run = do
    ann <- infer look flow
    (_, s) <- get
    lift (closeAnn s ann)

-- >>> signatureOf <$> typeFlow noIsos (FlPrim PSwap)
-- Left "Floor: the program does not determine the type (?0 x ?1) <-> (?1 x ?0)"
-- >>> signatureOf <$> typeFlow flipLookup (FlSeq (FlPrim (PAlloc (ValInt 0))) (FlTensor (FlIso "X") (FlIso "X")))
-- Right ((Unit + Unit),((Unit + Unit) x (Unit + Unit)),Isometry)
-- >>> let qubitPlusQubit = BTySum qubit qubit
-- >>> signatureOf <$> typeFlow (\_ _ -> Right (qubitPlusQubit, qubitPlusQubit, M.identity 4)) (whileTerm (FlBody "b"))
-- Right ((Unit + Unit),(Unit + Unit),Channel)

-- Denotations

-- A matrix for a reversible iso or isometry, or a channel acting on
-- a density matrix flattened row by row (entry (i, j) at i * n + j).
data Den = Lin (Matrix Cx) | Sup (Matrix Cx)

-- Read a matrix entry using zero-based row and column indices.
entry :: Matrix Cx -> Int -> Int -> Cx
-- impossible: every caller takes i and j inside the matrix, from the sizes its types give it.
entry m i j = M.getElem (i + 1) (j + 1) m

-- >>> entry (M.fromLists [[1, 2], [3, 4]]) 1 0
-- 3.0 :+ 0.0

-- The 0/1 matrix with one 1 in each column j, in row f j.
columnMap :: Int -> Int -> (Int -> Int) -> Matrix Cx
columnMap rows cols f = M.matrix rows cols (\(i, j) -> if i - 1 == f (j - 1) then 1 else 0)

-- >>> columnMap 2 2 (\j -> 1 - j)
-- ┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘
-- >>> columnMap 4 2 (\i -> i * 2)
-- ┌                       ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘

-- Conjugate and transpose a matrix.
dagger :: Matrix Cx -> Matrix Cx
dagger m = fmap C.conjugate (M.transpose m)

-- >>> dagger (M.fromLists [[0 C.:+ 1, 2], [0, 0]])
-- ┌                             ┐
-- │ 0.0 :+ (-1.0) 0.0 :+ (-0.0) │
-- │ 2.0 :+ (-0.0) 0.0 :+ (-0.0) │
-- └                             ┘

-- Form the tensor product of two matrices in product-basis order.
kron :: Matrix Cx -> Matrix Cx -> Matrix Cx
kron x y = M.matrix (r1 * r2) (c1 * c2) at where
  (r1, c1, r2, c2) = (M.nrows x, M.ncols x, M.nrows y, M.ncols y)
  -- Split a product-basis index and multiply its two component entries.
  at (i, j) = let (i1, i2) = (i - 1) `divMod` r2
                  (j1, j2) = (j - 1) `divMod` c2
              in entry x i1 j1 * entry y i2 j2

-- >>> let flipMatrix = M.fromLists [[0, 1], [1, 0]]
-- >>> kron flipMatrix (M.identity 2)
-- ┌                                             ┐
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- └                                             ┘

-- The superoperator of a linear map: rho |-> m rho m^dagger.
superoperator :: Den -> Matrix Cx
superoperator (Lin m) = kron m (fmap C.conjugate m)
superoperator (Sup s) = s

-- >>> superoperator (Lin flipMatrix)
-- ┌                                             ┐
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- └                                             ┘

-- Compute the matrix or superoperator of a typed combinator program.
denote :: Ann -> Result Den
denote (Ann a b _ node) = case node of
  NIso m -> return (Lin m)
  NPrim p -> primDen a b p
  NSeq f g -> do
    df <- denote f
    dg <- denote g
    return $ case (df, dg) of
      (Lin x, Lin y) -> Lin (y * x)
      _ -> Sup (superoperator dg * superoperator df)
  NSum f g -> do
    df <- denote f
    dg <- denote g
    case (df, dg) of
      (Lin x, Lin y) -> return (Lin (directSum x y))
      -- impossible: infer refuses a sum with a channel summand
      _ -> refuse "a sum of channels"
  NTensor f g -> tensorDen f g
  NTrace f -> traceDen f
  NArr f@(Ann _ _ level _) -> do
    d <- denote f
    return (if level == Isometry then Sup (superoperator d) else d)
  NLift f -> do
    d <- denote f
    n <- valueCount a
    case d of
      Lin m -> return (Lin (M.matrix (M.nrows m) n (\(i, j) -> M.getElem i j m)))
      _ -> refuse "lift requires a linear map"
  NHide f@(Ann _ (BTyProd x g) _ _) -> do
    d <- denote f
    nx <- valueCount x
    ng <- valueCount g
    return (Sup (discardSup nx ng * superoperator d))
  NHide _ -> refuse "hide requires a tensor output"
  NDagger f -> do
    d <- denote f
    case d of
      Lin m -> return (Lin (dagger m))
      _ -> refuse "dagger requires a unitary matrix"


-- >>> superoperator <$> (typeFlow flipLookup (FlSeq (FlIso "X") (FlIso "X")) >>= denote)
-- Right ┌                                             ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- └                                             ┘

-- Place two matrices on the diagonal of a larger block matrix.
directSum :: Matrix Cx -> Matrix Cx -> Matrix Cx
directSum x y = M.joinBlocks (x, M.zero (M.nrows x) (M.ncols y), M.zero (M.nrows y) (M.ncols x), y)

-- >>> directSum (M.fromLists [[1]]) flipMatrix
-- ┌                                  ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                                  ┘

-- The structural maps are identities on the enumeration (dist, factor, assocl,
-- assocr, unite, uniti keep every index); the others move or add indices.
primDen :: BaseType -> BaseType -> Prim -> Result Den
primDen a b p = do
  na <- valueCount a
  nb <- valueCount b
  case (p, a, b) of
    (PSwap, BTyProd x y, _) -> do
      nx <- valueCount x
      ny <- valueCount y
      return (Lin (columnMap nb na (\i -> let (ix, iy) = i `divMod` ny in iy * nx + ix)))
    (PSucc k, _, _) -> return (Lin (columnMap k k (\i -> (i + 1) `mod` k)))
    (PAlloc v, _, BTyProd _ y) -> do
      ny <- valueCount y
      iv <- valueIndex y v
      return (Lin (columnMap nb na (\i -> i * ny + iv)))
    (PClone, _, _) -> return (Lin (columnMap nb na (\i -> i * na + i)))
    (PDiscard, BTyProd x y, _) -> do
      nx <- valueCount x
      ny <- valueCount y
      return (Sup (discardSup nx ny))
    -- impossible: measure is desugared to clone ; discard
    (PMeasure, _, _) -> refuse "measure was not desugared"
    _ | na == nb -> return (Lin (M.identity na))
      | otherwise -> refuse ("the primitive " ++ show p ++ " at " ++ showType a ++ " " ++ arrowOf Unitary ++ " " ++ showType b)

-- >>> (\(Lin m) -> m) <$> primDen qubit qubit (PSucc 2)
-- Right ┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘
-- >>> (\(Lin m) -> m) <$> primDen qubitTimesQubit qubitTimesQubit PSwap
-- Right ┌                                             ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- └                                             ┘
-- >>> (\(Lin m) -> m) <$> primDen qubit qubitTimesQubit (PAlloc (ValInt 0))
-- Right ┌                       ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘
-- >>> (\(Lin m) -> m) <$> primDen qubit BTyUnit PId
-- Left "Floor: the primitive id at Qubit <-> Unit"

-- The partial trace over the right factor: (a x b) ~> a.
discardSup :: Int -> Int -> Matrix Cx
discardSup nx ny = M.matrix (nx * nx) (n * n) at where
  n = nx * ny
  -- Keep equal hidden indices when tracing out the right factor.
  at (r, c) = let (i, j) = (r - 1) `divMod` nx
                  (p, q) = (c - 1) `divMod` n
                  (pi', pk) = p `divMod` ny
                  (qj, qk) = q `divMod` ny
              in if pi' == i && qj == j && pk == qk then 1 else 0

-- >>> discardSup 2 1
-- ┌                                             ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- └                                             ┘
-- >>> discardSup 1 2
-- ┌                                             ┐
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- └                                             ┘

-- Combine two typed programs on simultaneous tensor factors.
tensorDen :: Ann -> Ann -> Result Den
tensorDen f@(Ann a1 b1 _ _) g@(Ann a2 b2 _ _) = do
  df <- denote f
  dg <- denote g
  case (df, dg) of
    (Lin x, Lin y) -> return (Lin (kron x y))
    _ -> do
      n1 <- valueCount a1
      m1 <- valueCount b1
      n2 <- valueCount a2
      m2 <- valueCount b2
      return (Sup (supTensor (superoperator df) (superoperator dg) (m1, n1) (m2, n2)))

-- >>> (\(Lin m) -> m) <$> tensorDen (Ann qubit qubit Unitary (NIso flipMatrix)) (Ann qubit qubit Unitary (NIso (M.identity 2)))
-- Right ┌                                             ┐
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- └                                             ┘

-- The superoperator of f * g from those of f (n1 -> m1) and g (n2 -> m2).
supTensor :: Matrix Cx -> Matrix Cx -> (Int, Int) -> (Int, Int) -> Matrix Cx
supTensor sf sg (m1, n1) (m2, n2) = M.matrix ((m1 * m2) ^ (2 :: Int)) ((n1 * n2) ^ (2 :: Int)) at where
  -- Regroup row and column indices by tensor factor before multiplying entries.
  at (r, c) =
    let (o1, o2) = (r - 1) `divMod` (m1 * m2)
        (r1, r2) = o1 `divMod` m2
        (s1, s2) = o2 `divMod` m2
        (i1, i2) = (c - 1) `divMod` (n1 * n2)
        (p1, p2) = i1 `divMod` n2
        (q1, q2) = i2 `divMod` n2
    in entry sf (r1 * m1 + s1) (p1 * n1 + q1) * entry sg (r2 * m2 + s2) (p2 * n2 + q2)

-- >>> supTensor (M.identity 1) (M.identity 1) (1, 1) (1, 1)
-- ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘

-- trace: the elimination of the loop-back summand

-- A clause system: a row for every input, exit (Left) or loop-back (Right),
-- holding the outputs it reaches, exit (Left) or loop-back (Right), with their
-- coefficients.  A loop-back input and the loop-back output of the same key are
-- the same wire.
type Rows e o k = Map.Map (Either e k) (Map.Map (Either o k) Cx)

-- Eliminate returning keys by the pattern-elimination rule (paper: prop:elim): a key
-- with self-loop d away from unit modulus is replaced in every other row by its
-- row without the self-loop, scaled by 1/(1-d). Near unit modulus, deletion needs
-- exactly zero represented incoming coefficients; a coupled pivot is refused.
eliminate :: (Ord e, Ord o, Ord k, Show k) => [k] -> Rows e o k -> Result (Map.Map e (Map.Map o Cx))
eliminate backs rows = do
  rows' <- foldM elimOne rows backs
  Map.fromList <$> mapM exitRow (Map.toList rows')

-- >>> eliminate [()] (Map.fromList [(Left 'a', Map.fromList [(Right (), 1)]), (Right (), Map.fromList [(Left 'b', 1)])])
-- Right (fromList [('a',fromList [('b',1.0 :+ 0.0)])])
-- >>> eliminate [()] (Map.fromList [(Left 'a', Map.fromList [(Left 'a', 1)]), (Right (), Map.fromList [(Right (), 1)])])
-- Right (fromList [('a',fromList [('a',1.0 :+ 0.0)])])

-- Eliminate one returning key when its row is present.
elimOne :: (Ord e, Ord o, Ord k, Show k) => Rows e o k -> k -> Result (Rows e o k)
elimOne rows q = maybe (return rows) (elimWith rows q) (Map.lookup (Right q) rows)

-- >>> elimOne (Map.fromList [(Left 'a', Map.empty)]) (0 :: Int)
-- Right (fromList [(Left 'a',fromList [])])
-- >>> elimOne (Map.fromList [(Left 'a', Map.fromList [(Left 'a', 0.6), (Right 0, 0.8)]), (Right 0, Map.fromList [(Left 'a', 0.8), (Right 0, -0.6)])]) (0 :: Int)
-- Right (fromList [(Left 'a',fromList [(Left 'a',1.0 :+ 0.0)])])

-- Substitute one returning row, refusing an uncertain coupled near-unit pivot.
elimWith :: (Ord e, Ord o, Ord k, Show k) => Rows e o k -> k -> Map.Map (Either o k) Cx -> Result (Rows e o k)
elimWith rows q rq
  | C.magnitude d >= 1 - 1e-9 =
      if any (\r -> weight r /= 0) (Map.elems others)
      then refuse ("numerical refusal: near-unit pivot for the loop-back value " ++ show q ++
                   " is coupled; Double cannot certify elimination")
      else return (Map.map (Map.delete (Right q)) others)
  | otherwise = return (Map.map substitute others)
  where
    d = weight rq
    -- Read the coefficient that reaches the selected returning key.
    weight r = Map.findWithDefault 0 (Right q) r
    others = Map.delete (Right q) rows
    rq' = Map.map (/ (1 - d)) (Map.delete (Right q) rq)
    -- Substitute the selected return row into one remaining input row.
    substitute r = case Map.lookup (Right q) r of
      Nothing -> r
      Just s -> Map.unionWith (+) (Map.delete (Right q) r) (Map.map (* s) rq')

-- >>> elimWith (Map.fromList [(Left 'a', Map.fromList [(Right 0, 1)]), (Right 0, Map.fromList [(Right 0, 1)])]) (0 :: Int) (Map.fromList [(Right 0, 1)])
-- Left "Floor: numerical refusal: near-unit pivot for the loop-back value 0 is coupled; Double cannot certify elimination"
-- >>> elimWith (Map.fromList [(Left 'a', Map.fromList [(Right 0, 1e-7)])]) (0 :: Int) (Map.fromList [(Right 0, 0.999999999999995)])
-- Left "Floor: numerical refusal: near-unit pivot for the loop-back value 0 is coupled; Double cannot certify elimination"
-- >>> elimWith (Map.fromList [(Left 'a', Map.fromList [(Right 0, 0 C.:+ 1e-300)])]) (0 :: Int) (Map.fromList [(Right 0, 1)])
-- Left "Floor: numerical refusal: near-unit pivot for the loop-back value 0 is coupled; Double cannot certify elimination"
-- >>> elimWith (Map.fromList [(Left 'a', Map.fromList [(Left 'b', 1), (Right 0, 0)])]) (0 :: Int) (Map.fromList [(Right 0, 0.999999999999995)])
-- Right (fromList [(Left 'a',fromList [(Left 'b',1.0 :+ 0.0)])])

-- Read an external row after returning rows have been eliminated.
exitRow :: (Ord o, Show k) => (Either e k, Map.Map (Either o k) Cx) -> Result (e, Map.Map o Cx)
exitRow (Left e, r) = return (e, Map.fromList [(o, s) | (Left o, s) <- Map.toList r])
-- impossible: every loop-back row was eliminated
exitRow (Right k, _) = refuse ("the loop-back row " ++ show k ++ " was not eliminated")

-- >>> exitRow (Left 'a', Map.fromList [(Left 'b', 0.6), (Right (), 0.8)])
-- Right ('a',fromList [('b',0.6 :+ 0.0)])
-- >>> exitRow (Right 'k', Map.empty :: Map.Map (Either Char Char) Cx)
-- Left "Floor: the loop-back row 'k' was not eliminated"

-- Close the matching return summands of a typed matrix or superoperator.
traceDen :: Ann -> Result Den
traceDen body@(Ann (BTySum a c) (BTySum b _) _ _) = do
  na <- valueCount a
  nb <- valueCount b
  nc <- valueCount c
  dbody <- denote body
  case dbody of
    Lin m -> Lin <$> traceLin na nb nc m
    Sup s -> Sup <$> traceSup na nb nc s
-- impossible: infer gives a trace body the type (a + c) -> (b + c)
traceDen _ = refuse "trace of a body whose type is not a sum"

-- >>> (\(Lin m) -> m) <$> traceDen (Ann qubit qubit Unitary (NIso flipMatrix))
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> (\(Lin m) -> m) <$> traceDen (Ann BTyUnit BTyUnit Unitary (NIso (M.identity 1)))
-- Left "Floor: trace of a body whose type is not a sum"

-- The coherent loop: the elimination on the matrix of the body, a unitary or an
-- isometry (nb + nc rows, na + nc columns); the result is the execution formula.
traceLin :: Int -> Int -> Int -> Matrix Cx -> Result (Matrix Cx)
traceLin na nb nc m = do
  -- Separate an external basis index from a returning one.
  let side n i = if i < n then Left i else Right (i - n)
  -- Collect one matrix column by the output values it reaches.
  let row j = Map.fromList [(side nb i, entry m i j) | i <- [0 .. nb + nc - 1], entry m i j /= 0]
  let rows = Map.fromList [(side na j, row j) | j <- [0 .. na + nc - 1]]
  out <- eliminate [0 .. nc - 1] rows
  checkTraceColumns [(show j, column) | (j, column) <- Map.toAscList out]
  return (M.matrix nb na (\(i, j) -> maybe 0 (Map.findWithDefault 0 (i - 1)) (Map.lookup (j - 1) out)))

-- >>> traceLin 1 1 1 flipMatrix
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> traceLin 2 2 2 (M.fromLists [[0, 0.6, 0, -0.8], [0.6, 0, -0.8, 0], [0, 0.8, 0, 0.6], [0.8, 0, 0.6, 0]])
-- Right ┌                             ┐
-- │ (-1.0) :+ 0.0    0.0 :+ 0.0 │
-- │    0.0 :+ 0.0 (-1.0) :+ 0.0 │
-- └                             ┘
-- >>> traceLin 1 2 1 (M.fromLists [[0.6, 0.8], [0, 0], [0.8, -0.6]])
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘
-- >>> traceLin 1 2 1 (M.fromLists [[1, 0], [0, 0], [0, 1]])
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘

-- Classical feedback uses the body's superoperator (paper: eq:meas) on the
-- diagonal blocks only (inputs block diagonal, the cross terms of the outputs
-- dropped), then the same elimination over the pairs of loop-back values.
traceSup :: Int -> Int -> Int -> Matrix Cx -> Result (Matrix Cx)
traceSup na nb nc s = do
  -- Keep matrix entries whose two indices lie in the same external or return block.
  let block n (p, q) | p < n && q < n = Just (Left (p, q))
                     | p >= n && q >= n = Just (Right (p - n, q - n))
                     | otherwise = Nothing
  -- Enumerate the two basis indices of a density-matrix block.
  let pairs n = [(p, q) | p <- [0 .. n - 1], q <- [0 .. n - 1]]
  -- Flatten an input matrix-entry index in row order.
  let col (p, q) = p * (na + nc) + q
  -- Flatten an output matrix-entry index in row order.
  let rowIx (r, t) = r * (nb + nc) + t
  -- Collect retained superoperator outputs for one input matrix entry.
  let row pq = Map.fromList [(k, z) | rt <- pairs (nb + nc), Just k <- [block nb rt],
                                      let z = entry s (rowIx rt) (col pq), z /= 0]
  let rows = Map.fromList [(k, row pq) | pq <- pairs (na + nc), Just k <- [block na pq]]
  out <- eliminate (pairs nc) rows
  -- Read an external superoperator entry from the eliminated table.
  let at (i, j) = let (r, t) = (i - 1) `divMod` nb
                      (p, q) = (j - 1) `divMod` na
                  in maybe 0 (Map.findWithDefault 0 (r, t)) (Map.lookup (p, q) out)
  return (M.matrix (nb * nb) (na * na) at)

-- >>> traceSup 1 1 1 (superoperator (Lin flipMatrix))
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> traceSup 2 2 2 (superoperator (Lin (M.fromLists [[0, 0.6, 0, -0.8], [0.6, 0, -0.8, 0], [0, 0.8, 0, 0.6], [0.8, 0, 0.6, 0]])))
-- Right ┌                                                                                                             ┐
-- │ 0.47058823529411775 :+ 0.0                 0.0 :+ 0.0                 0.0 :+ 0.0  0.5294117647058824 :+ 0.0 │
-- │                 0.0 :+ 0.0 0.47058823529411775 :+ 0.0  0.5294117647058824 :+ 0.0                 0.0 :+ 0.0 │
-- │                 0.0 :+ 0.0  0.5294117647058825 :+ 0.0 0.47058823529411786 :+ 0.0                 0.0 :+ 0.0 │
-- │  0.5294117647058825 :+ 0.0                 0.0 :+ 0.0                 0.0 :+ 0.0 0.47058823529411786 :+ 0.0 │
-- └                                                                                                             ┘

-- Running a program

-- A pure state is a column vector; a mixed one a density matrix.
data State = Vec (Matrix Cx) | Dens (Matrix Cx)

-- Apply a matrix or superoperator, forming a density matrix when needed.
applyDen :: Den -> State -> State
applyDen (Lin m) (Vec v) = Vec (m * v)
applyDen (Lin m) (Dens r) = Dens (m * r * dagger m)
applyDen d (Vec v) = applyDen d (Dens (v * dagger v))
applyDen (Sup s) (Dens r) = Dens (M.fromList m m (M.toList (s * M.fromList (n * n) 1 (M.toList r)))) where
  n = M.nrows r
  m = isqrt (M.nrows s)
  -- For a square row count, return its integer square root.
  isqrt k = length (takeWhile (\i -> i * i < k) [0 ..])

-- >>> (\(Vec v) -> v) (applyDen (Lin flipMatrix) (Vec (M.fromLists [[1], [0]])))
-- ┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> (\(Dens r) -> r) (applyDen (Sup (discardSup 1 2)) (Vec (M.fromLists [[0.6], [0.8]])))
-- ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘

-- Run a node on a state; a sequence runs its parts one after the other.
runAnn :: Ann -> State -> Result State
runAnn (Ann _ _ _ (NSeq f g)) st = runAnn f st >>= runAnn g
runAnn ann st = (`applyDen` st) <$> denote ann

-- >>> (\(Vec v) -> v) <$> (typeFlow flipLookup (FlSeq (FlIso "X") (FlIso "X")) >>= \ann -> runAnn ann (Vec (M.fromLists [[1], [0]])))
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘

-- The input vector of a state literal, a linear combination of closed values.
stateVector :: BaseType -> [(Scale, Value)] -> Result (Matrix Cx)
stateVector ty st = do
  n <- valueCount ty
  ixs <- mapM (valueIndex ty . snd) st
  let amps = Map.fromListWith (+) (zip ixs (map (toComplex . fst) st))
  let v = M.matrix n 1 (\(i, _) -> Map.findWithDefault 0 (i - 1) amps)
  let norm2 = sum (map (\z -> C.magnitude z ^ (2 :: Int)) (M.toList v))
  when (isNaN norm2 || isInfinite norm2) $
    refuse "the input state has a nonfinite squared norm"
  when (abs (norm2 - 1) > 1e-9) $
    refuse ("the input state has squared norm " ++ fmtR norm2 ++ ", expected 1")
  return v

-- >>> stateVector qubit [(1, ValInt 0)]
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘
-- >>> stateVector qubit [(0.6, ValInt 0), (0.8, ValInt 1)]
-- Right ┌            ┐
-- │ 0.6 :+ 0.0 │
-- │ 0.8 :+ 0.0 │
-- └            ┘
-- >>> stateVector qubit [(1, ValInt 0), (1, ValInt 1)]
-- Left "Floor: the input state has squared norm 2, expected 1"
-- >>> stateVector qubit [(0/0, ValInt 0)]
-- Left "Floor: the input state has a nonfinite squared norm"
-- >>> stateVector qubit [(1/0, ValInt 0)]
-- Left "Floor: the input state has a nonfinite squared norm"
-- >>> stateVector qubit [(1, ValInt 2)]
-- Left "Floor: the value 2 is not a closed value of type Qubit"

-- Expand and type a program under the paper's source rules.
elaborateFlow :: IsoLookup -> Flow -> Result (Flow, Ann)
elaborateFlow = elaborateWith True

-- Expand count, while and measure, then type the core. With True the paper's
-- source rules apply, so only a reversible body may be closed, counted or
-- measured. False keeps the inherited feedback experiments outside those
-- rules. The displayed derivation is kept when factoring the tag typechecks,
-- and otherwise the program is typed with a separate bit for each observation.
elaborateWith :: Bool -> IsoLookup -> Flow -> Result (Flow, Ann)
elaborateWith finiteSource look flow = do
  when finiteSource (checkLoopKinds flow)
  core <- desugar look flow
  case typeFlow look core of
    Right ann -> return (core, ann)
    Left reason -> do
      tagged <- desugarWith taggedWhileTerm look flow
      if tagged == core then Left reason else do
        ann <- typeFlow look tagged
        return (tagged, ann)

-- Only a reversible body may be closed, counted or measured by a source loop.
checkLoopKinds :: Flow -> Result ()
checkLoopKinds flow = case flow of
  FlTrace f | Just body <- whileExpansion f -> reversible "while" body
  FlTrace f -> reversible "trace" f
  FlCount _ f -> reversible "count" f
  FlWhile f -> reversible "while" f
  FlSeq f g -> both f g
  FlSum f g -> both f g
  FlTensor f g -> both f g
  FlArr f -> go f
  FlLift f -> go f
  FlHide f -> go f
  FlDagger f -> go f
  _ -> return ()
  where
    go = checkLoopKinds
    -- Check source-loop restrictions in both component programs.
    both f g = go f >> go g
    -- Require a reversible loop operand before checking its nested programs.
    reversible name f = do
      unless (programKind f == Unitary) $ refuse (name ++ " expects a reversible body")
      go f

-- The printed expansion of while exposes its classical feedback explicitly.
whileExpansion :: Flow -> Maybe Flow
whileExpansion body@(FlSeq f _) = case whileTerm f of
  FlTrace expanded | body == expanded -> Just f
  _ -> case taggedWhileTerm f of
    FlTrace expanded | body == expanded -> Just f
    _ -> Nothing
whileExpansion _ = Nothing

-- The constructors determine the map kind before type variables are solved.
programKind :: Flow -> Level
programKind flow = case flow of
  FlPrim (PAlloc _) -> Isometry
  FlPrim PClone -> Isometry
  FlPrim PDiscard -> Channel
  FlPrim PMeasure -> Channel
  FlSeq f g -> max (go f) (go g)
  FlSum f g -> max (go f) (go g)
  FlTensor f g -> max (go f) (go g)
  FlArr f -> if go f == Unitary then Isometry else Channel
  FlLift _ -> Isometry
  FlHide _ -> Channel
  FlCount _ _ -> Isometry
  FlWhile _ -> Channel
  FlTrace f -> go f
  FlDagger f -> go f
  _ -> Unitary
  where go = programKind

-- >>> fmap (show . fst) (elaborateFlow flipLookup (FlIso "X"))
-- Right "X"

-- Print a combinator's types and outputs on its supplied state or all basis inputs.
runFloor :: IsoLookup -> FloorProgram -> Result String
runFloor = runFloorUsing elaborateFlow

-- Execute older feedback experiments without treating them as paper syntax.
runLegacyFloor :: IsoLookup -> FloorProgram -> Result String
runLegacyFloor = runFloorUsing (elaborateWith False)

-- Print the same observations after the selected frontend checks its syntax.
runFloorUsing :: (IsoLookup -> Flow -> Result (Flow, Ann)) -> IsoLookup -> FloorProgram -> Result String
runFloorUsing elaborate look (FloorProgram flow input) = do
  (core, ann@(Ann a b lvl _)) <- elaborate look flow
  na <- valueCount a
  inputs <- case input of
    Just st -> (\v -> [(showState st, v)]) <$> stateVector a st
    Nothing -> return [(l, M.matrix na 1 (\(i, _) -> if i == j then 1 else 0)) | (j, l) <- zip [1 ..] (basisLabels a)]
  outs <- mapM (runOne ann lvl) inputs
  let header = ["term: " ++ show flow, "core: " ++ show core,
                "type: " ++ showType a ++ " " ++ arrowOf lvl ++ " " ++ showType b]
  return (unlines (header ++ concatMap (showOutput flow b) outs))

-- >>> runFloor noIsos (FloorProgram (FlPrim PId) Nothing)
-- Left "Floor: the program does not determine the type ?0 <-> ?0"
-- >>> either putStrLn putStr (runFloor flipLookup (FloorProgram (FlIso "X") Nothing))
-- term: X
-- core: X
-- type: Qubit <-> Qubit
-- on 0:
--   output: 1 . 1
--   squared norm: 1
-- on 1:
--   output: 1 . 0
--   squared norm: 1
-- >>> readFile "examples/loops/sugar/flip.iso" >>= either putStrLn putStr . Run.runFloor
-- term: flip
-- core: flip
-- type: Qubit <-> Qubit
-- on 0:
--   output: -1 . 0
--   squared norm: 1
-- on 1:
--   output: -1 . 1
--   squared norm: 1
-- >>> let rus = "round rus : Qubit + Qubit = {exit 0 <-> [3/5 . exit 1 + 4/5 . back 0]; exit 1 <-> [3/5 . exit 0 + -4/5 . back 1]; back 0 <-> [4/5 . exit 1 + -3/5 . back 0]; back 1 <-> [-4/5 . exit 0 + -3/5 . back 1]} count 8 rus"
-- >>> either putStrLn putStr (Run.runFloor rus)
-- term: count 8 rus
-- core: alloc 0 ; trace (factor ; rus * id ; dist ; id + (id * (succ 8)))
-- type: Qubit >-> (Qubit x Fin 8)
-- on 0:
--   count 0: weight 0.338465684328;  data 0.581778036994 . 1
--   count 1: weight 0.423714001966;  data 0.650933177804 . 1
--   count 2: weight 0.152537040708;  data -0.390559906682 . 1
--   count 3: weight 0.054913334655;  data 0.234335944009 . 1
--   count 4: weight 0.019768800476;  data -0.140601566406 . 1
--   count 5: weight 0.007116768171;  data 0.084360939843 . 1
--   count 6: weight 0.002562036542;  data -0.050616563906 . 1
--   count 7: weight 0.000922333155;  data 0.030369938344 . 1
--   total weight: 1
-- on 1:
--   count 0: weight 0.338465684328;  data 0.581778036994 . 0
--   count 1: weight 0.423714001966;  data 0.650933177804 . 0
--   count 2: weight 0.152537040708;  data -0.390559906682 . 0
--   count 3: weight 0.054913334655;  data 0.234335944009 . 0
--   count 4: weight 0.019768800476;  data -0.140601566406 . 0
--   count 5: weight 0.007116768171;  data 0.084360939843 . 0
--   count 6: weight 0.002562036542;  data -0.050616563906 . 0
--   count 7: weight 0.000922333155;  data 0.030369938344 . 0
--   total weight: 1

-- Run one named input using a vector or density matrix as the program requires.
runOne :: Ann -> Level -> (String, Matrix Cx) -> Result (String, State)
runOne ann lvl (name, v) = do
  let st0 = if lvl == Channel then Dens (v * dagger v) else Vec v
  out <- runAnn ann st0
  return (name, out)

-- >>> (\(n, Vec v) -> (n, v)) <$> (typeFlow flipLookup (FlIso "X") >>= \ann -> runOne ann Unitary ("0", M.fromLists [[1], [0]]))
-- Right ("0",┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 │
-- └            ┘)

-- Printing

-- A real with twelve decimals, trailing zeros removed.
fmtR :: Double -> String
fmtR x = if s == "-0" then "0" else s where
  raw = showFFloat (Just 12) x ""
  s = if '.' `elem` raw then dropWhileEnd (== '.') (dropWhileEnd (== '0') raw) else raw

-- >>> map fmtR [0.36, -0.64, 1.0e-14, 9 / 17]
-- ["0.36","-0.64","0","0.529411764706"]

-- Print a complex scalar, omitting components below the display threshold.
fmtC :: Cx -> String
fmtC z
  | abs im < 5e-13 = fmtR re
  | abs re < 5e-13 = fmtR im ++ "i"
  | otherwise = fmtR re ++ (if im < 0 then "-" else "+") ++ fmtR (abs im) ++ "i"
  where re = C.realPart z
        im = C.imagPart z

-- >>> map fmtC [0.6 C.:+ 0, 0.5 C.:+ 0.8660254037844386, 0 C.:+ (-1)]
-- ["0.6","0.5+0.866025403784i","-1i"]

-- Print a supplied input as a combination of closed values.
showState :: [(Scale, Value)] -> String
showState [(1, v)] = show v
showState st = unwords (zipWith term [0 :: Int ..] st) where
  -- Print one supplied input component and its preceding separator.
  term i (s, v) = (if i == 0 then "" else "+ ") ++ fmtC (toComplex s) ++ " . " ++ show v

-- >>> showState [(1, ValInt 0)]
-- "0"
-- >>> showState [(0.6, ValInt 0), (0.8, ValInt 1)]
-- "0.6 . 0 + 0.8 . 1"

-- Print the vector's significant amplitudes beside their basis labels.
showVector :: [String] -> [Cx] -> String
showVector labels amps = case [fmtC z ++ " . " ++ l | (l, z) <- zip labels amps, C.magnitude z >= 5e-13] of
  [] -> "0"
  ts -> intercalate "  +  " ts

-- >>> showVector ["0", "1"] [0, 0]
-- "0"
-- >>> showVector ["0", "1"] [0.6, 0.8]
-- "0.6 . 0  +  0.8 . 1"

-- Print one output vector, density matrix or retained count.
showOutput :: Flow -> BaseType -> (String, State) -> [String]
showOutput flow b (name, out) = ("on " ++ name ++ ":") : map ("  " ++) body where
  body = case (flow, b, out) of
    (FlCount k _, BTyProd d _, Vec v) -> showRecord k (basisLabels d) v
    (_, _, Vec v) -> ["output: " ++ showVector (basisLabels b) (M.toList v),
                      "squared norm: " ++ fmtR (sum (map ((^ (2 :: Int)) . C.magnitude) (M.toList v)))]
    (_, _, Dens r) -> showDensity (basisLabels b) r

-- >>> mapM_ putStrLn (showOutput (FlIso "X") qubit ("0", Vec (M.fromLists [[0], [1]])))
-- on 0:
--   output: 1 . 1
--   squared norm: 1

-- The record of a recording loop: for every count, its weight and the data
-- state on it (unnormalised, so that it is the exit map applied to the input).
showRecord :: Int -> [String] -> Matrix Cx -> [String]
showRecord k labels v =
  [ "count " ++ show c ++ ": weight " ++ fmtR (sum (map ((^ (2 :: Int)) . C.magnitude) xs)) ++
    ";  data " ++ showVector labels xs
  | c <- [0 .. k - 1], let xs = [entry v (i * k + c) 0 | i <- [0 .. length labels - 1]] ] ++
  ["total weight: " ++ fmtR (sum (map ((^ (2 :: Int)) . C.magnitude) (M.toList v)))]

-- >>> mapM_ putStrLn (showRecord 2 ["0", "1"] (M.fromLists [[0.6], [0], [0], [0.8]]))
-- count 0: weight 0.36;  data 0.6 . 0
-- count 1: weight 0.64;  data 0.8 . 1
-- total weight: 1

-- Print a density matrix with basis labels and its trace.
showDensity :: [String] -> Matrix Cx -> [String]
showDensity labels r =
  ("density matrix, rows and columns " ++ unwords labels ++ ":") :
  ["[ " ++ unwords (map fmtC row) ++ " ]" | row <- M.toLists r] ++
  ["trace: " ++ fmtR (sum [C.realPart (entry r i i) | i <- [0 .. M.nrows r - 1]])]

-- >>> mapM_ putStrLn (showDensity ["0", "1"] (M.fromLists [[0.36, 0.48], [0.48, 0.64]]))
-- density matrix, rows and columns 0 1:
-- [ 0.36 0.48 ]
-- [ 0.48 0.64 ]
-- trace: 1
