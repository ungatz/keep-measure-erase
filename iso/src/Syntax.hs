-- | The types, programs and closed values of iso. A loop sends the
-- right summand of its body back around.

module Syntax (module Syntax, module OrdComplex) where

import qualified Data.List as L
import qualified Data.Map.Strict as Map
import Data.Tuple (swap)
import OrdComplex

type Scale = OrdComplex Double

-- Keep the first non-equal comparison, or use the second comparison.
andOrd :: Ordering -> Ordering -> Ordering
andOrd GT _ = GT
andOrd EQ o = o
andOrd LT _ = LT

-- >>> andOrd EQ LT
-- LT
-- >>> andOrd LT GT
-- LT
-- >>> [andOrd a b | a <- [LT, EQ, GT], b <- [LT, EQ, GT]]
-- [LT,LT,LT,LT,EQ,GT,GT,GT,GT]

-- Type
data BaseType =
  BTyZero
  | BTyUnit
  | BTyInt
  | BTyList BaseType
  | BTyVar String
  | BTySum BaseType BaseType
  | BTyProd BaseType BaseType
  | BTyMu String BaseType
  deriving (Eq, Ord)

-- >>> BTyUnit
-- Unit
-- >>> BTySum BTyUnit BTyUnit
-- (Unit + Unit)
-- >>> BTyMu "x" (BTySum BTyUnit (BTyVar "x"))
-- Mu x. (Unit + x)
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> BTySum qubit qubit
-- ((Unit + Unit) + (Unit + Unit))

-- A base type without list, Int and Mu (a type variable is not a closed type either).
finiteType :: BaseType -> Bool
finiteType BTyZero = True
finiteType BTyUnit = True
finiteType BTyInt = False
finiteType (BTyList _) = False
finiteType (BTyVar _) = False
finiteType (BTySum l r) = finiteType l && finiteType r
finiteType (BTyProd l r) = finiteType l && finiteType r
finiteType (BTyMu _ _) = False

-- >>> finiteType BTyUnit
-- True
-- >>> finiteType BTyInt
-- False
-- >>> finiteType (BTyProd BTyUnit (BTyList BTyUnit))
-- False
-- >>> finiteType (BTySum BTyUnit BTyUnit)
-- True

-- Print the native type spelling, retaining sums and products.
instance Show BaseType where
  show BTyZero = "0"
  show BTyUnit = "Unit"
  show BTyInt = "Int"
  show (BTyList t) = "[" ++ show t ++ "]"
  show (BTyVar var) = var
  show (BTySum lt rt) = "(" ++ show lt ++ " + " ++ show rt ++ ")"
  show (BTyProd lt rt) = "(" ++ show lt ++ " x " ++ show rt ++ ")"
  show (BTyMu var bodyT) = "Mu " ++ var ++ ". " ++ show bodyT

data IsoType =
  ITyBase BaseType BaseType
  | ITyFun BaseType BaseType IsoType
  deriving (Eq, Ord)

-- >>> ITyBase BTyUnit BTyUnit
-- Unit <-> Unit
-- >>> ITyFun BTyUnit BTyUnit (ITyBase BTyInt BTyInt)
-- (Unit <-> Unit) -> Int <-> Int
-- >>> let qubitPlusQubit = BTySum qubit qubit
-- >>> ITyBase qubitPlusQubit qubitPlusQubit
-- ((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit))

-- Print the input and output types of a reversible iso.
instance Show IsoType where
  show (ITyBase lt rt) = show lt ++ " <-> " ++ show rt
  show (ITyFun lt rt bodyT) = "(" ++ show lt ++ " <-> " ++ show rt ++ ") -> " ++ show bodyT

type ProgramType = Either BaseType IsoType

-- Syntax
data Value =
  ValUnit
  | ValInt Int
  | ValSuc Value
  | ValEmpty
  | ValCons Value Value
  | ValVar String
  | ValLInj Value
  | ValRInj Value
  | ValPair Value Value
  | ValAnn Value BaseType
  deriving (Eq, Ord)

-- >>> ValUnit
-- unit
-- >>> ValCons (ValInt 1) (ValCons (ValInt 2) ValEmpty)
-- 1:[2]
-- >>> ValAnn (ValVar "x") BTyUnit
-- x
-- >>> ValPair (ValLInj ValUnit) (ValRInj (ValVar "y"))
-- <left unit, right y>

-- Print a source value with its tags and pair structure.
instance Show Value where
  show ValUnit = "unit"
  show (ValInt n) = show n
  show (ValSuc n) = "suc " ++ show n
  show ValEmpty = "[]"
  show (ValCons v1 ValEmpty) = "[" ++ show v1 ++ "]"
  show (ValCons v1 v2) = show v1 ++ ":" ++ show v2
  show (ValVar var) = var
  show (ValLInj v) = "left " ++ show v
  show (ValRInj v) = "right " ++ show v
  show (ValPair l r) = "<" ++ show l ++ ", " ++ show r ++ ">"
  show (ValAnn v _) = show v

data Exp =
  ExpVal Value
  | ExpLet Pattern Iso Pattern Exp
  | ExpScale Scale Exp
  | ExpPlus [Exp]
  deriving (Eq, Ord)

-- >>> ExpVal ValUnit
-- unit
-- >>> ExpScale 0.6 (ExpVal (ValLInj (ValVar "y")))
-- (0.6 :+ 0.0) * left y
-- >>> ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") (ExpPlus [ExpScale 0.6 (ExpVal (ValLInj (ValVar "y"))), ExpScale 0.8 (ExpVal (ValRInj (ValVar "y")))])
-- let y = X x in ((0.6 :+ 0.0) * left y + (0.8 :+ 0.0) * right y)

-- Print scalar combinations and local iso applications.
instance Show Exp where
  show (ExpVal v) = show v
  show (ExpLet pat iso pat' body) =
    "let " ++ show pat ++ " = " ++ show iso ++ " " ++ show pat' ++ " in " ++ show body
  show (ExpScale c e) = "(" ++ show c ++ ") * " ++ show e
  show (ExpPlus []) = "zero"
  show (ExpPlus es) = "(" ++ L.intercalate " + " (map show es) ++ ")"

data Pattern =
  PtSingleVar String
  | PtMultiVar [String]
  | PtUnit
  | PtPair Pattern Pattern
  deriving (Eq, Ord)

-- >>> PtSingleVar "x"
-- x
-- >>> PtMultiVar ["x", "y"]
-- <x, y>

-- Print a local argument or result pattern.
instance Show Pattern where
  show (PtSingleVar var) = var
  show (PtMultiVar vars) = "<" ++ (L.intercalate ", " vars) ++ ">"
  show PtUnit = "unit"
  show (PtPair p q) = "<" ++ show p ++ ", " ++ show q ++ ">"

-- List the variables a local pattern binds, from left to right.
patternNames :: Pattern -> [String]
patternNames (PtSingleVar x) = [x]
patternNames (PtMultiVar xs) = xs
patternNames PtUnit = []
patternNames (PtPair p q) = patternNames p ++ patternNames q

data Iso =
  IsoValue [(Value, Exp)]
  | IsoVar String
  | IsoLam String BaseType BaseType Iso
  | IsoApp Iso Iso
  | IsoFix String BaseType BaseType Iso
  | IsoTrace Iso
  | IsoSeq Iso Iso
  | IsoSum Iso Iso
  | IsoTensor Iso Iso
  | IsoDagger Iso
  | IsoAnn Iso IsoType
  deriving (Eq, Ord)

-- >>> IsoValue []
-- {}
-- >>> let flipClauses = [(ValLInj ValUnit, ExpVal (ValRInj ValUnit)), (ValRInj ValUnit, ExpVal (ValLInj ValUnit))]
-- >>> IsoValue flipClauses
-- {left unit <-> right unit; right unit <-> left unit}
-- >>> IsoTrace (IsoVar "flipBody")
-- trace flipBody

-- Print source isos and their combinators.
instance Show Iso where
  show (IsoValue clauses) =
    "{" ++ (L.intercalate "; " (map (\(f,s) -> (show f) ++ " <-> " ++ (show s)) clauses)) ++ "}"
  show (IsoVar var) = var
  show (IsoLam var lhs rhs body) =
    "\\" ++
    var ++ " :: (" ++ show lhs ++ " <-> " ++ show rhs ++ ")" ++
    " ->" ++ show body
  show (IsoApp rator rand) = "[" ++ show rator ++ " " ++ show rand ++ "]"
  show (IsoFix var lhs rhs iso) =
    "fix " ++
    var ++ " :: (" ++ show lhs ++ " <-> " ++ show rhs ++ ")" ++
    " ->" ++ show iso
  show (IsoTrace iso) = "trace " ++ show iso
  show (IsoSeq f g) = "(" ++ show f ++ " ; " ++ show g ++ ")"
  show (IsoSum f g) = "(" ++ show f ++ " ⊕ " ++ show g ++ ")"
  show (IsoTensor f g) = "(" ++ show f ++ " ⊗ " ++ show g ++ ")"
  show (IsoDagger f) = "dagger " ++ show f
  show (IsoAnn iso _) = show iso

data Term =
  TmUnit
  | TmInt Int
  | TmEmpty
  | TmCons Term Term
  | TmVar String
  | TmLInj Term
  | TmRInj Term
  | TmPair Term Term
  | TmIsoApp Iso Term
  | TmLet Pattern Term Term
  | TmSuc Term         -- internal use
  | TmScale Scale Term
  | TmPlus [Term]
  | TmAnn Term BaseType
  deriving (Eq, Ord)

-- >>> TmUnit
-- unit
-- >>> TmCons (TmInt 1) TmEmpty
-- [1]
-- >>> TmIsoApp (IsoVar "X") (TmLInj TmUnit)
-- (X left unit)
-- >>> TmLet (PtMultiVar ["x", "y"]) (TmPair TmUnit (TmInt 2)) (TmVar "y")
-- let <x, y> = <unit, 2> in y

-- Print the source term and its applications.
instance Show Term where
  show TmUnit = "unit"
  show (TmInt n) = show n
  show TmEmpty = "[]"
  show (TmCons v1 TmEmpty) = "[" ++ show v1 ++ "]"
  show (TmCons v1 v2) = show v1 ++ ":" ++ show v2
  show (TmVar var) = var
  show (TmLInj v) = "left " ++ show v
  show (TmRInj v) = "right " ++ show v
  show (TmPair l r) = "<" ++ show l ++ ", " ++ show r ++ ">"
  show (TmIsoApp iso tm) = "(" ++ show iso ++ " " ++ show tm ++ ")"
  show (TmLet pat rhs body) =
    "let " ++ show pat ++ " = " ++ show rhs ++ " in " ++ show body
  show (TmSuc t) = "suc " ++ show t
  show (TmScale c t) = "(" ++ show c ++ ") * " ++ show t
  show (TmPlus tms) = "(" ++ L.intercalate " + " (map show tms) ++ ")"
  show (TmAnn v _) = show v

data Program =
  PgTm Term
  | PgIs Iso
  deriving (Eq, Ord)

-- >>> PgTm TmUnit
-- unit
-- >>> PgIs (IsoTrace (IsoVar "cycle"))
-- trace cycle

-- Print the final term or iso of a file.
instance Show Program where
  show (PgTm tm) = show tm
  show (PgIs iso) = show iso

-- Combinator programs compose checked isos and structural maps. Allocation
-- and basis copying produce isometries. Hiding a tensor factor produces a
-- channel (paper: app:effect-rules). count and while are the two loops other
-- than trace, written as sugar, and measure is clone ; discard.
data Prim =
  PId
  | PSwap
  | PAssocL
  | PAssocR
  | PDist
  | PFactor
  | PUnitE
  | PUnitI
  | PSucc Int
  | PAlloc Value
  | PClone
  | PDiscard
  | PMeasure
  deriving (Eq, Ord)

-- >>> [PId, PSwap, PAssocL, PAssocR, PDist, PFactor, PUnitE, PUnitI, PClone, PDiscard, PMeasure]
-- [id,swap,assocl,assocr,dist,factor,unite,uniti,clone,discard,measure]
-- >>> [PSucc 3, PAlloc (ValLInj ValUnit)]
-- [succ 3,alloc left unit]

-- Print the keyword of a structural or effect operation.
instance Show Prim where
  show PId = "id"
  show PSwap = "swap"
  show PAssocL = "assocl"
  show PAssocR = "assocr"
  show PDist = "dist"
  show PFactor = "factor"
  show PUnitE = "unite"
  show PUnitI = "uniti"
  show (PSucc k) = "succ " ++ show k
  show (PAlloc v) = "alloc " ++ show v
  show PClone = "clone"
  show PDiscard = "discard"
  show PMeasure = "measure"

data Flow =
  FlIso String
  | FlSource Iso
  | FlBody String
  | FlPrim Prim
  | FlSeq Flow Flow
  | FlSum Flow Flow
  | FlTensor Flow Flow
  | FlTrace Flow
  | FlCount Int Flow
  | FlWhile Flow
  | FlArr Flow
  | FlLift Flow
  | FlHide Flow
  | FlDagger Flow
  deriving (Eq, Ord)

-- >>> FlIso "X"
-- X
-- >>> FlSeq (FlPrim (PAlloc ValUnit)) (FlIso "X")
-- alloc unit ; X
-- >>> FlSum (FlIso "X") (FlPrim PId)
-- X + id
-- >>> FlWhile (FlIso "flip")
-- while flip
-- >>> FlCount 8 (FlIso "rus")
-- count 8 rus

-- Print a combinator program in execution order.
instance Show Flow where
  show (FlIso x) = x
  show (FlSource iso) = show iso
  show (FlBody x) = "body " ++ x
  show (FlPrim p) = show p
  show (FlSeq f g) = show f ++ " ; " ++ show g
  show (FlSum f g) = showFlowArg f ++ " + " ++ showFlowArg g
  show (FlTensor f g) = showFlowArg f ++ " * " ++ showFlowArg g
  show (FlTrace f) = "trace " ++ showFlowArg f
  show (FlCount k f) = "count " ++ show k ++ " " ++ showFlowArg f
  show (FlWhile f) = "while " ++ showFlowArg f
  show (FlArr f) = "arr " ++ showFlowArg f
  show (FlLift f) = "lift " ++ showFlowArg f
  show (FlHide f) = "hide " ++ showFlowArg f
  show (FlDagger f) = "dagger " ++ showFlowArg f

-- An argument of a combinator, bracketed unless it is a name or a primitive
-- without an argument.
showFlowArg :: Flow -> String
showFlowArg f@(FlIso _) = show f
showFlowArg f@(FlBody _) = show f
showFlowArg f@(FlPrim (PSucc _)) = "(" ++ show f ++ ")"
showFlowArg f@(FlPrim (PAlloc _)) = "(" ++ show f ++ ")"
showFlowArg f@(FlPrim _) = show f
showFlowArg f = "(" ++ show f ++ ")"

-- >>> showFlowArg (FlIso "X")
-- "X"
-- >>> showFlowArg (FlPrim (PSucc 1))
-- "(succ 1)"
-- >>> showFlowArg (FlSeq (FlIso "X") (FlIso "X"))
-- "(X ; X)"

-- A combinator program and its optional input state (a
-- linear combination of closed values).
data FloorProgram = FloorProgram Flow (Maybe [(Scale, Value)])
  deriving (Eq, Show)

-- >>> FloorProgram (FlIso "X") Nothing
-- FloorProgram X Nothing
-- >>> FloorProgram (FlWhile (FlIso "flip")) (Just [(1, ValInt 0)])
-- FloorProgram while flip (Just [(1.0 :+ 0.0,0)])

-- Value
data ProgramBaseValue =
  PBValUnit
  | PBValInt Int
  | PBValSuc ProgramBaseValue
  | PBValEmpty
  | PBValCons ProgramBaseValue ProgramBaseValue
  | PBValVar String
  | PBValLeft ProgramBaseValue
  | PBValRight ProgramBaseValue
  | PBValPair ProgramBaseValue ProgramBaseValue
  deriving (Eq, Ord)

-- >>> PBValUnit
-- unit
-- >>> PBValCons (PBValInt 1) (PBValCons (PBValInt 2) PBValEmpty)
-- (1:[2])
-- >>> let zero = PBValLeft PBValUnit
-- >>> PBValRight zero
-- right left unit

-- Print a closed value returned by the interpreter.
instance Show ProgramBaseValue where
  show PBValUnit = "unit"
  show (PBValInt n) = show n
  show (PBValSuc n) = "suc " ++ show n
  show PBValEmpty = "[]"
  show (PBValCons v PBValEmpty) = "[" ++ show v ++"]"
  show (PBValCons v vs) = "(" ++ show v ++ ":" ++ show vs ++ ")"
  show (PBValVar var) = var
  show (PBValLeft v) = "left " ++ show v
  show (PBValRight v) = "right " ++ show v
  show (PBValPair l r) = "<" ++ show l ++ ", " ++ show r ++ ">"

data ProgramIsoValue =
  PIValBase [(ProgramBaseValue , Exp)] ValEnv
  | PIValLam String Iso ValEnv
  deriving (Eq)

-- >>> PIValBase [] EmptyVEnv
-- {}
-- >>> PIValBase [(PBValUnit, ExpVal ValUnit)] EmptyVEnv
-- {unit <-> unit}
-- >>> PIValLam "f" (IsoVar "f") EmptyVEnv
-- \f -> f

-- Print an evaluated iso without exposing its saved environment.
instance Show ProgramIsoValue where
  show (PIValBase pairs _) =
    "{" ++ (L.intercalate "; " (map (\(f,s) -> (show f) ++ " <-> " ++ (show s)) pairs)) ++ "}"
  show (PIValLam var iso _) = "\\" ++ var ++ " -> " ++ show iso

data ProgramValue =
  PB ProgramBaseValue
  | PI ProgramIsoValue
  | PQ EntangledValue
  deriving (Eq)

-- >>> show (PQ [])
-- "zero"
-- >>> PB PBValUnit
-- unit
-- >>> let one = PBValRight PBValUnit
-- >>> PQ [(0.6, zero), (0.8, one)]
-- 0.6 :+ 0.0 * left unit + 0.8 :+ 0.0 * right unit

-- Print a returned value, superposition or iso.
instance Show ProgramValue where
  show (PB v) = show v
  show (PI i) = show i
  show (PQ []) = "zero"
  show (PQ [(s,v)]) = show s ++ " * " ++ show v
  show (PQ ((s,v):vs)) = show s ++ " * " ++ show v ++ " + " ++ show (PQ vs)

-- A closed value as the source writes it: 0 and 1 for the values of a qubit
-- (Unit + Unit), <a, b> for a pair.  With the first argument True the outermost
-- left and right print as exit and back, the summands of a loop body.
showClosedAt :: Bool -> BaseType -> ProgramBaseValue -> String
showClosedAt False (BTySum BTyUnit BTyUnit) (PBValLeft PBValUnit) = "0"
showClosedAt False (BTySum BTyUnit BTyUnit) (PBValRight PBValUnit) = "1"
showClosedAt top (BTySum lt _) (PBValLeft v) = (if top then "exit " else "left ") ++ showClosedArg lt v
showClosedAt top (BTySum _ rt) (PBValRight v) = (if top then "back " else "right ") ++ showClosedArg rt v
showClosedAt _ (BTyProd lt rt) (PBValPair l r) =
  "<" ++ showClosedAt False lt l ++ ", " ++ showClosedAt False rt r ++ ">"
showClosedAt _ _ v = show v

-- >>> showClosedAt False BTyUnit PBValUnit
-- "unit"
-- >>> showClosedAt False qubit one
-- "1"
-- >>> showClosedAt False (BTyProd qubit BTyInt) (PBValPair zero (PBValInt 3))
-- "<0, 3>"
-- >>> showClosedAt True qubitPlusQubit (PBValRight zero)
-- "back 0"

-- The argument of exit, back, left or right, with parentheses where needed.
showClosedArg :: BaseType -> ProgramBaseValue -> String
showClosedArg ty v = case showClosedAt False ty v of
  str@('<' : _) -> str
  str | ' ' `elem` str -> "(" ++ str ++ ")"
      | otherwise -> str

-- >>> showClosedArg BTyInt (PBValInt 3)
-- "3"
-- >>> showClosedArg (BTySum BTyInt BTyInt) (PBValLeft (PBValInt 3))
-- "(left 3)"
-- >>> showClosedArg (BTyProd BTyInt BTyInt) (PBValPair (PBValInt 1) (PBValInt 2))
-- "<1, 2>"

-- Operations over entangled values
-- Apply a value constructor to each component, keeping its amplitude.
distrib1 :: (ProgramBaseValue -> ProgramBaseValue) -> EntangledValue -> EntangledValue
distrib1 f vs = [(fst v, f $ snd v) | v <- vs]

-- >>> distrib1 PBValLeft []
-- []
-- >>> distrib1 PBValLeft [(0.6, PBValUnit), (0.8, PBValInt 1)]
-- [(0.6 :+ 0.0,left unit),(0.8 :+ 0.0,left 1)]

-- Combine two superpositions, multiplying the amplitudes of each pair.
distrib2 :: (ProgramBaseValue -> ProgramBaseValue -> ProgramBaseValue) -> EntangledValue -> EntangledValue -> EntangledValue
distrib2 f vs1 vs2 = [(fst v1 * fst v2, f (snd v1) (snd v2)) | v1 <- vs1, v2 <- vs2]

-- >>> distrib2 PBValPair [] [(1, PBValUnit)]
-- []
-- >>> distrib2 PBValPair [(0.6, PBValUnit), (0.8, PBValInt 1)] [(0.5, PBValInt 2), (0.5, PBValInt 3)]
-- [(0.3 :+ 0.0,<unit, 2>),(0.3 :+ 0.0,<unit, 3>),(0.4 :+ 0.0,<1, 2>),(0.4 :+ 0.0,<1, 3>)]

-- Collect the amplitudes of each closed value into one table entry.
toTable :: EntangledValue -> Map.Map ProgramBaseValue Scale
toTable vs = foldr f Map.empty vs where
  f (s, v) acc = if Map.member v acc then Map.adjust (+ s) v acc else Map.insert v s acc

-- >>> toTable []
-- fromList []
-- >>> toTable [(0.5, PBValUnit), (0.5, PBValUnit), (1, PBValInt 2)]
-- fromList [(unit,1.0 :+ 0.0),(2,1.0 :+ 0.0)]

-- Add two superpositions and combine amplitudes of equal closed values.
mergeEnt :: EntangledValue -> EntangledValue -> EntangledValue
mergeEnt vs1 vs2 = L.map swap $ Map.toList $ toTable (vs1 ++ vs2)

-- >>> mergeEnt [] []
-- []
-- >>> mergeEnt [(0.6, PBValUnit)] [(0.4, PBValUnit), (1, PBValInt 2)]
-- [(1.0 :+ 0.0,unit),(1.0 :+ 0.0,2)]
-- >>> mergeEnt [(1, PBValUnit)] [(-1, PBValUnit)]
-- [(0.0 :+ 0.0,unit)]

-- Multiply every amplitude by the given scalar without normalizing.
scaleEnt :: Scale -> EntangledValue -> EntangledValue
scaleEnt s vs = map (\v -> (s * fst v, snd v)) vs

-- >>> scaleEnt 2 []
-- []
-- >>> scaleEnt (0 :+ 1) [(0.5, PBValUnit), (0.5, PBValInt 2)]
-- [(0.0 :+ 0.5,unit),(0.0 :+ 0.5,2)]

-- Value Environment
data ValEnv =
  EmptyVEnv
  | ExtendIsoVEnv String ProgramIsoValue ValEnv
  | ExtendBaseVEnv String EntangledValue ValEnv
  | ExtendIsoRecEnv [String] [Iso] ValEnv
  deriving (Eq, Show)

-- >>> EmptyVEnv
-- EmptyVEnv
-- >>> ExtendBaseVEnv "x" [(1, PBValUnit)] EmptyVEnv
-- ExtendBaseVEnv "x" [(1.0 :+ 0.0,unit)] EmptyVEnv

type TypEnv = [(String , ProgramType)]
type LinearEnv = [(String , Int)]
type Result a = Either String a
type EntangledValue = [(Scale, ProgramBaseValue)]
type Declaration = Either IsoType Iso
type Declarations = [(String, Either IsoType Iso)]
type Definition = (String, Iso)
type Definitions = [Definition]

-- Return a refusal with the component name attached to its message.
reportErr :: String -> String -> Result a
reportErr tag msg = Left $ tag ++ msg

-- >>> reportErr "Interpreter: " "Cannot find the value x" :: Result ()
-- Left "Interpreter: Cannot find the value x"
