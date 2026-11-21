-- | Check that clauses cover the input basis and their images are orthogonal.

module OrthoCheck (odCheck) where

import Columns (checkColumns)
import Control.Monad (unless, when)
import Convert (isUnitary)
import Data.Foldable (toList)
import Data.List (group, intercalate, sort, sortBy)
import qualified Data.Map.Strict as Map
import Data.Sequence (Seq, Seq(Empty, (:<|), (:|>)), (<|), (><), fromList)
import Expand (expandType)
import qualified Interp
import Data.Matrix (fromLists)
import Numeric (showFFloat)
import Syntax

-- The prefix attached to clause-admission refusals.
moduleName :: String
moduleName = "Orthogonal Check: "

-- >>> moduleName
-- "Orthogonal Check: "


-- A new exhaustivity check using the orthogonal decomposition of "From Symmetric
-- Pattern-Matching to Quantum Control" (FoSSaCS 2018).
-- Instead of checking if a list of values is orthogonally decompositional, we
-- build a tree according to types. For each value in vals, we try to add it to
-- the existing tree. If it can be added to exactly one branch of the tree, then
-- we continue; if the branch that this value can be added has been occupied,
-- then we have a duplication error; if in the end, there are some branches in
-- this tree that haven't been occupied, then the patterns are non-exhausting.
--
-- This is a similar implementation to https://github.com/chessai/theseus.

-- Check definition dimensions, admit their isos and admit the final program.
odCheck :: (Definitions, Program) -> Result (Definitions, Program)
odCheck (defs, pgm) = do
  mapM_ (checkFiniteDimensions . snd) defs
  defs' <- odDefs defs
  pgm' <- admitProgram defs' pgm
  return (defs', pgm')

-- >>> odCheck ([], PgTm TmUnit)
-- Right ([],unit)
-- >>> readFile "examples/loops/sugar/flip.iso" >>= print . fmap snd . Run.check
-- Right flip
-- >>> readFile "examples/refusals/sugar/nonunitary.iso" >>= print . fmap snd . Run.check
-- Left "Orthogonal Check: The given scales cannot compose a unitary matrix: the column of the clause for exit 0 has squared norm 1.170000, expected 1"
-- >>> readFile "examples/refusals/sugar/nonorthogonal.iso" >>= print . fmap snd . Run.check
-- Left "Orthogonal Check: The given scales cannot compose a unitary matrix: the columns of the clauses for exit 0 and exit 1 are not orthogonal, the modulus of their inner product is 1.000000"
-- >>> readFile "examples/refusals/sugar/nonexhaustive.iso" >>= print . fmap snd . Run.check
-- Left "Orthogonal Check: Missing patterns for: [back 1]"

-- Count the supported finite bases without constructing their values.
finiteCardinality :: BaseType -> Maybe Integer
finiteCardinality BTyZero = Just 0
finiteCardinality BTyUnit = Just 1
finiteCardinality (BTySum a b) = (+) <$> finiteCardinality a <*> finiteCardinality b
finiteCardinality (BTyProd a b) = (*) <$> finiteCardinality a <*> finiteCardinality b
finiteCardinality _ = Nothing

-- >>> finiteCardinality BTyUnit
-- Just 1
-- >>> let cardBit = BTySum BTyUnit BTyUnit
-- >>> finiteCardinality (BTyProd cardBit cardBit)
-- Just 4
-- >>> let cardProduct n = foldr BTyProd BTyUnit (replicate n cardBit)
-- >>> map finiteCardinality [cardProduct 100, cardProduct 101, BTySum (cardProduct 100) BTyUnit] == map Just [2^100, 2^101, 2^100 + 1]
-- True
-- >>> map finiteCardinality [BTyInt, BTyList BTyUnit, BTyVar "a", BTyMu "a" (BTyVar "a"), BTySum BTyUnit BTyInt, BTyProd BTyUnit (BTyList BTyUnit)] == replicate 6 Nothing
-- True

-- Reject an impossible table before expanding any definition's columns.
-- Only annotation wrappers are peeled; applications and abstract isos keep
-- their existing admission path. Equal dimensions still need every later check.
checkFiniteDimensions :: Iso -> Result ()
checkFiniteDimensions (IsoAnn (IsoValue _) (ITyBase a b)) =
  case (finiteCardinality a, finiteCardinality b) of
    (Just n, Just m) | n /= m ->
      Left $ moduleName ++ "A finite iso needs equally many input and output values"
    _ -> return ()
checkFiniteDimensions (IsoAnn inner _) = checkFiniteDimensions inner
checkFiniteDimensions _ = return ()

-- >>> let rectangular = ITyBase BTyUnit cardBit
-- >>> checkFiniteDimensions (IsoAnn (IsoAnn (IsoValue []) rectangular) rectangular)
-- Left "Orthogonal Check: A finite iso needs equally many input and output values"
-- >>> checkFiniteDimensions (IsoAnn (IsoVar "R") rectangular)
-- Right ()
-- >>> checkFiniteDimensions (IsoAnn (IsoValue []) (ITyBase BTyInt cardBit))
-- Right ()
-- >>> fmap (const "admitted") (Run.check "P :: Unit <-> (Unit x Unit) P = {unit <-> <unit, unit>} P")
-- Right "admitted"
-- >>> fmap (const "admitted") (Run.check "P :: (Qubit x Unit) <-> Qubit P = {<0, unit> <-> 0; <1, unit> <-> 1} P")
-- Right "admitted"
-- >>> fmap (const "checked") (Run.check "R :: Unit <-> Qubit R = R R")
-- Left "Reduce: R refers to R before its definition"

-- Admit each definition using the file's source iso definitions.
odDefs :: Definitions -> Result Definitions
odDefs defs = mapM admit defs where
  -- Admit one named iso while retaining its definition name.
  admit (var, iso) = do
    iso' <- admitIso defs False iso
    return (var, iso')

-- Check every closed finite result, including a result wrapped in a fixpoint.
admitIso :: Definitions -> Bool -> Iso -> Result Iso
admitIso defs body iso = do
  checked <- admitStructure defs body iso
  case checked of
    IsoAnn node (ITyBase a b)
      | finiteType a && finiteType b && not (table node) ->
          checkInstantiation defs body a b checked
    _ -> return ()
  return checked
  where
    table (IsoValue _) = True
    table (IsoAnn f _) = table f
    table _ = False

-- Finite tables are checked by their evaluated columns, not by erasing local calls.
admitStructure :: Definitions -> Bool -> Iso -> Result Iso
admitStructure _ body (IsoAnn (IsoValue pairs) ty@(ITyBase a b))
  | all closedClause pairs = do
      unitaryClauses body a b pairs
      return (IsoAnn (IsoValue pairs) ty)
admitStructure defs body (IsoAnn (IsoValue pairs) ty@(ITyBase a b))
  | Right inputs <- expandType a, Right outputs <- expandType b = do
      finiteCoverage body a inputs (map fst pairs)
      unless (length inputs == length outputs) $
        Left $ moduleName ++ "A finite iso needs equally many input and output values"
      finiteDependencies defs [] [] (IsoValue pairs)
      pairs' <- mapM (\(v, e) -> do e' <- admitExp defs e; return (v, e')) pairs
      value <- Interp.interpDefsPg (defs, PgIs (IsoAnn (IsoValue pairs') ty))
      columns <- case value of
        PI fun -> mapM (column fun) inputs
        -- impossible: a clause table evaluates to a base iso.
        _ -> Left $ moduleName ++ "A finite clause table did not evaluate to an iso"
      unless (all (all (`elem` outputs) . Map.keys . snd) columns) $
        Left $ moduleName ++ "An evaluated column contains a value outside the output type"
      unitaryColumns body a columns
      return (IsoAnn (IsoValue pairs') ty)
  where
    -- Evaluate one ground input and combine coefficients of equal output values.
    column fun input = do
      terms <- Interp.applyIso fun [(1, input)]
      return (input, Map.fromListWith (+) [(v, s) | (s, v) <- terms])
admitStructure defs _ (IsoAnn (IsoTrace inner) ty) = do
  inner' <- admitIso defs True inner
  return (IsoAnn (IsoTrace inner') ty)
admitStructure defs body (IsoAnn inner@(IsoAnn _ _) ty) = do
  inner' <- admitIso defs body inner
  return (IsoAnn inner' ty)
admitStructure defs body (IsoAnn (IsoSeq f g) ty) =
  (\f' g' -> IsoAnn (IsoSeq f' g') ty) <$> admitIso defs body f <*> admitIso defs body g
admitStructure defs body (IsoAnn (IsoSum f g) ty) =
  (\f' g' -> IsoAnn (IsoSum f' g') ty) <$> admitIso defs body f <*> admitIso defs body g
admitStructure defs body (IsoAnn (IsoTensor f g) ty) =
  (\f' g' -> IsoAnn (IsoTensor f' g') ty) <$> admitIso defs body f <*> admitIso defs body g
admitStructure defs body (IsoAnn (IsoDagger f) ty) =
  (\f' -> IsoAnn (IsoDagger f') ty) <$> admitIso defs body f
admitStructure defs body (IsoAnn (IsoApp f g) ty@(ITyBase a b))
  | finiteType a && finiteType b = do
      f' <- admitIso defs False f
      g' <- admitIso defs False g
      let checked = IsoAnn (IsoApp f' g') ty
      return checked
admitStructure _ _ iso = odIso iso

-- Count matches of actual basis inputs; an empty pattern instance set is harmless.
finiteCoverage :: Bool -> BaseType -> [ProgramBaseValue] -> [Value] -> Result ()
finiteCoverage body ty inputs patterns = do
  counts <- mapM count inputs
  let missing = [v | (v, n) <- counts, n == 0]
      repeated = [v | (v, n) <- counts, n > 1]
      names = intercalate ", " . map (showClosedAt body ty)
  unless (null missing) $ Left $ moduleName ++ "Missing patterns for: [" ++ names missing ++ "]"
  unless (null repeated) $ Left $ moduleName ++ "Duplicate patterns: [" ++ names repeated ++ "]"
  where
    -- Count source clauses that the operational matcher selects for this input.
    count input = do
      matches <- mapM (`Interp.matchesPattern` input) patterns
      return (input, length (filter id matches))

-- >>> finiteCoverage False BTyZero [] [ValVar "x"]
-- Right ()

-- Check the actual finite columns after supplying a higher-order iso argument.
checkInstantiation :: Definitions -> Bool -> BaseType -> BaseType -> Iso -> Result ()
checkInstantiation defs body a b iso = do
  inputs <- expandType a
  outputs <- expandType b
  unless (length inputs == length outputs) $
    Left $ moduleName ++ "A finite iso needs equally many input and output values"
  finiteDependencies defs [] [] iso
  value <- Interp.interpDefsPg (defs, PgIs iso)
  case value of
    PI fun -> do
      columns <- mapM (column fun) inputs
      unless (all (all (`elem` outputs) . Map.keys . snd) columns) $
        Left $ moduleName ++ "An evaluated column contains a value outside the output type"
      unitaryColumns body a columns
    _ -> Left $ moduleName ++ "A finite iso application did not evaluate to an iso"
  where
    -- Evaluate one instantiated input and combine equal output values.
    column fun input = do
      terms <- Interp.applyIso fun [(1, input)]
      return (input, Map.fromListWith (+) [(v, s) | (s, v) <- terms])

-- >>> let scalarTy = ITyBase BTyUnit BTyUnit
-- >>> fmap (const "admitted") (admitIso [] False (IsoAnn (IsoValue [(ValAnn (ValVar "x") BTyUnit, ExpVal (ValVar "x"))]) scalarTy))
-- Right "admitted"

-- Every embedded iso must itself pass admission, even if later scales cancel it.
admitExp :: Definitions -> Exp -> Result Exp
admitExp _ e@(ExpVal _) = return e
admitExp defs (ExpLet p iso q e) =
  ExpLet p <$> admitIso defs False iso <*> pure q <*> admitExp defs e
admitExp defs (ExpScale s e) = ExpScale s <$> admitExp defs e
admitExp defs (ExpPlus es) = ExpPlus <$> mapM (admitExp defs) es

-- >>> admitExp [] (ExpVal ValUnit)
-- Right unit

-- Term application must check an anonymous iso just as name lookup checks a definition.
admitTerm :: Definitions -> Term -> Result Term
admitTerm defs tm = case tm of
  TmUnit -> return tm
  TmInt _ -> return tm
  TmEmpty -> return tm
  TmCons a b -> TmCons <$> go a <*> go b
  TmVar _ -> return tm
  TmLInj a -> TmLInj <$> go a
  TmRInj a -> TmRInj <$> go a
  TmPair a b -> TmPair <$> go a <*> go b
  TmIsoApp iso a -> TmIsoApp <$> admitIso defs False iso <*> go a
  TmLet p a b -> TmLet p <$> go a <*> go b
  TmSuc a -> TmSuc <$> go a
  TmScale s a -> TmScale s <$> go a
  TmPlus as -> TmPlus <$> mapM go as
  TmAnn a ty -> (`TmAnn` ty) <$> go a
  where go = admitTerm defs

-- >>> admitTerm [] TmUnit
-- Right unit

-- A finite column check must not start an unbounded recursive evaluation.
finiteDependencies :: Definitions -> [String] -> [String] -> Iso -> Result ()
finiteDependencies defs path bound iso = case iso of
  IsoVar x | x `elem` bound -> return ()
           | x `elem` path -> Left $ moduleName ++ "Finite column expansion has a recursive dependency at " ++ x
           | otherwise -> case lookup x defs of
               Just value -> finiteDependencies defs (x:path) [] value
               Nothing -> Left $ moduleName ++ "Finite column expansion has no definition for " ++ x
  IsoValue pairs -> mapM_ (expression . snd) pairs
  IsoLam x _ _ e -> finiteDependencies defs path (x:bound) e
  IsoApp f g -> go f >> go g
  IsoFix x _ _ e -> finiteDependencies defs path (x:bound) e
  IsoTrace e -> go e
  IsoSeq f g -> go f >> go g
  IsoSum f g -> go f >> go g
  IsoTensor f g -> go f >> go g
  IsoDagger f -> go f
  IsoAnn e _ -> go e
  where
    go = finiteDependencies defs path bound
    -- Follow dependencies of embedded iso calls in a clause expression.
    expression (ExpVal _) = return ()
    expression (ExpLet _ f _ e) = go f >> expression e
    expression (ExpScale _ e) = expression e
    expression (ExpPlus es) = mapM_ expression es

-- >>> finiteDependencies [] [] [] (IsoValue [])
-- Right ()
-- >>> finiteDependencies [] [] [] (IsoVar "missing")
-- Left "Orthogonal Check: Finite column expansion has no definition for missing"

-- >>> odDefs []
-- Right []
-- >>> odDefs [("X", IsoVar "Y")]
-- Left "Orthogonal Check: Cannot do OD check for an iso without type annotation."
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> let qubitToQubit = ITyBase qubit qubit
-- >>> let flipClauses = [(ValLInj ValUnit, ExpVal (ValRInj ValUnit)), (ValRInj ValUnit, ExpVal (ValLInj ValUnit))]
-- >>> odDefs [("X", IsoAnn (IsoValue flipClauses) qubitToQubit)]
-- Right [("X",{left unit <-> right unit; right unit <-> left unit})]

-- Admit the final source iso or the isos embedded in a term.
admitProgram :: Definitions -> Program -> Result Program
admitProgram defs (PgIs iso) = PgIs <$> admitIso defs False iso
admitProgram defs (PgTm tm) = PgTm <$> admitTerm defs tm

-- >>> admitProgram [] (PgTm TmUnit)
-- Right unit
-- >>> let unitToUnit = ITyBase BTyUnit BTyUnit
-- >>> admitProgram [] (PgIs (IsoAnn (IsoValue [(ValUnit, ExpVal ValUnit)]) unitToUnit))
-- Right {unit <-> unit}
-- >>> admitProgram [] (PgIs (IsoAnn (IsoValue [(ValLInj ValUnit, ExpVal (ValLInj ValUnit))]) qubitToQubit))
-- Left "Orthogonal Check: Missing patterns for: [1]"

-- Require an annotated iso and check its supported decomposition.
odIso :: Iso -> Result Iso
odIso (IsoAnn iso ty) = do
  iso' <- odIsoWithType ty iso
  return $ (IsoAnn iso' ty)
odIso _ = Left $ moduleName ++ "Cannot do OD check for an iso without type annotation."

-- >>> odIso (IsoValue [(ValUnit, ExpVal ValUnit)])
-- Left "Orthogonal Check: Cannot do OD check for an iso without type annotation."
-- >>> odIso (IsoAnn (IsoValue [(ValUnit, ExpVal ValUnit)]) unitToUnit)
-- Right {unit <-> unit}

-- Check the clauses and proper subprograms at an iso's supplied type.
odIsoWithType :: IsoType -> Iso -> Result Iso
odIsoWithType ty (IsoValue pairs) = do
  pairs' <- odPairsWithType False ty pairs
  return (IsoValue pairs')
odIsoWithType _ (IsoVar var) = return (IsoVar var)
odIsoWithType _ (IsoLam var lTy rTy iso) = do
  iso' <- odIso iso
  return (IsoLam var lTy rTy iso')
odIsoWithType _ (IsoApp rator rand) = do
  rator' <- odIso rator
  rand' <- odIso rand
  return $ (IsoApp rator' rand')
odIsoWithType _ (IsoFix var lTy rTy iso) = do
  iso' <- odIso iso
  return (IsoFix var lTy rTy iso')
odIsoWithType _ (IsoTrace iso) = IsoTrace <$> odBody iso
odIsoWithType _ (IsoSeq f g) = IsoSeq <$> odIso f <*> odIso g
odIsoWithType _ (IsoSum f g) = IsoSum <$> odIso f <*> odIso g
odIsoWithType _ (IsoTensor f g) = IsoTensor <$> odIso f <*> odIso g
odIsoWithType _ (IsoDagger f) = IsoDagger <$> odIso f
odIsoWithType _ (IsoAnn iso ty) = odIsoWithType ty iso

-- >>> odIsoWithType unitToUnit (IsoVar "X")
-- Right X
-- >>> odIsoWithType qubitToQubit (IsoValue [(ValAnn (ValVar "x") qubit, ExpVal (ValAnn (ValVar "x") qubit))])
-- Right {x <-> x}
-- >>> odIsoWithType qubitToQubit (IsoValue [(ValLInj ValUnit, ExpVal (ValRInj ValUnit)), (ValLInj ValUnit, ExpVal (ValLInj ValUnit))])
-- Left "Orthogonal Check: Missing patterns for: [1]"

-- The body of a trace: its clauses name their summands exit and back.
odBody :: Iso -> Result Iso
odBody (IsoAnn (IsoValue pairs) ty) = do
  pairs' <- odPairsWithType True ty pairs
  return (IsoAnn (IsoValue pairs') ty)
odBody iso = odIso iso

-- >>> odBody (IsoVar "B")
-- Left "Orthogonal Check: Cannot do OD check for an iso without type annotation."
-- >>> odBody (IsoAnn (IsoValue flipClauses) qubitToQubit)
-- Right {left unit <-> right unit; right unit <-> left unit}
-- >>> odBody (IsoAnn (IsoValue [(ValLInj ValUnit, ExpVal (ValRInj ValUnit))]) qubitToQubit)
-- Left "Orthogonal Check: Missing patterns for: [back unit]"

-- The flag is True for the body of a trace.
-- Check clause coverage and output admission, using exit/back names when requested.
odPairsWithType :: Bool -> IsoType -> [(Value, Exp)] -> Result [(Value, Exp)]
odPairsWithType body (ITyBase lTy rTy) pairs
  | all closedClause pairs = do
      unitaryClauses body lTy rTy pairs
      return pairs
  | otherwise = do
      vs <- odVals lTy $ map fst pairs
      es <- odExps rTy $ map snd pairs
      return $ zip vs es
odPairsWithType _ ty _ = Left $ moduleName ++ "Impossible case: not a base iso type: " ++ show ty

-- >>> odPairsWithType False qubitToQubit [(ValLInj ValUnit, ExpVal (ValRInj ValUnit))]
-- Left "Orthogonal Check: Missing patterns for: [1]"
-- >>> odPairsWithType True qubitToQubit [(ValLInj ValUnit, ExpVal (ValRInj ValUnit))]
-- Left "Orthogonal Check: Missing patterns for: [back unit]"
-- >>> odPairsWithType False (ITyFun BTyUnit BTyUnit unitToUnit) []
-- Left "Orthogonal Check: Impossible case: not a base iso type: (Unit <-> Unit) -> Unit <-> Unit"

-- Clauses on closed patterns, with scalar sums of closed terms on the right: the
-- matrix of coefficients (a row for every output, a column for every clause) is
-- checked to be unitary directly, up to 1e-9.
-- Test whether a clause has closed values and no local iso application.
closedClause :: (Value, Exp) -> Bool
closedClause (v, e) = closedVal v && closedExp e

-- >>> closedClause (ValUnit, ExpVal ValUnit)
-- True
-- >>> closedClause (ValVar "x", ExpVal (ValVar "x"))
-- False
-- >>> let image0 = ExpPlus [ExpScale 0.6 (ExpVal (ValLInj ValUnit)), ExpScale 0.8 (ExpVal (ValRInj ValUnit))]
-- >>> closedClause (ValLInj ValUnit, image0)
-- True

-- Test whether a source value contains no value variables.
closedVal :: Value -> Bool
closedVal (ValVar _) = False
closedVal (ValSuc v) = closedVal v
closedVal (ValCons v vs) = closedVal v && closedVal vs
closedVal (ValLInj v) = closedVal v
closedVal (ValRInj v) = closedVal v
closedVal (ValPair l r) = closedVal l && closedVal r
closedVal (ValAnn v _) = closedVal v
closedVal _ = True

-- >>> closedVal ValUnit
-- True
-- >>> closedVal (ValPair (ValInt 1) (ValVar "x"))
-- False

-- Test whether an expression combines only closed values without local iso calls.
closedExp :: Exp -> Bool
closedExp (ExpVal v) = closedVal v
closedExp (ExpLet {}) = False
closedExp (ExpScale _ e) = closedExp e
closedExp (ExpPlus es) = all closedExp es

-- >>> closedExp (ExpVal (ValInt 1))
-- True
-- >>> closedExp (ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") (ExpVal ValUnit))
-- False

-- Read a source value as an interpreter value, removing its type annotations.
closedBase :: Value -> ProgramBaseValue
closedBase ValUnit = PBValUnit
closedBase (ValInt n) = PBValInt n
closedBase (ValSuc v) = PBValSuc (closedBase v)
closedBase ValEmpty = PBValEmpty
closedBase (ValCons v vs) = PBValCons (closedBase v) (closedBase vs)
closedBase (ValVar x) = PBValVar x
closedBase (ValLInj v) = PBValLeft (closedBase v)
closedBase (ValRInj v) = PBValRight (closedBase v)
closedBase (ValPair l r) = PBValPair (closedBase l) (closedBase r)
closedBase (ValAnn v _) = closedBase v

-- >>> closedBase ValUnit
-- unit
-- >>> closedBase (ValAnn (ValLInj (ValInt 0)) (BTySum BTyInt BTyUnit))
-- left 0
-- >>> closedBase (ValPair (ValLInj ValUnit) (ValRInj ValUnit))
-- <left unit, right unit>

-- Check closed-table coverage and the norms and inner products of its columns.
unitaryClauses :: Bool -> BaseType -> BaseType -> [(Value, Exp)] -> Result ()
unitaryClauses body lTy rTy pairs = do
  let columns = [(closedBase v, Map.fromListWith (+) [(closedBase w, s) | (s, w) <- valOfExp e]) | (v, e) <- pairs]
      outs = Map.fromList [(closedBase w, w) | (_, e) <- pairs, (_, w) <- valOfExp e]
  covers lTy (map fst pairs) (map fst columns)
  covers rTy (Map.elems outs) (Map.keys outs)
  when (Map.size outs /= length pairs) $
    Left $ prefix ++ show (length pairs) ++ " clauses (columns) but " ++ show (Map.size outs) ++ " outputs (rows)"
  unitaryColumns body lTy columns
  where
    prefix = moduleName ++ "The given scales cannot compose a unitary matrix: "
    -- The values must be those of the type, each once.  For a type that cannot be
    -- expanded, use the orthogonal decomposition.
    covers ty vals bases = case expandType ty of
      Left _ -> () <$ odVals ty vals
      Right allVals -> do
        let missing = filter (`notElem` bases) allVals
            twice = [v | v : _ : _ <- group (sort bases)]
            names = intercalate ", " . map (showClosedAt body ty)
        unless (null missing) $ Left $ moduleName ++ "Missing patterns for: [" ++ names missing ++ "]"
        unless (null twice) $ Left $ moduleName ++ "Duplicate patterns: [" ++ names twice ++ "]"

-- Check all evaluated amplitudes, including phases introduced by local applications.
unitaryColumns :: Bool -> BaseType -> [(ProgramBaseValue, Map.Map ProgramBaseValue Scale)] -> Result ()
unitaryColumns body lTy columns = do
  let prefix = moduleName ++ "The given scales cannot compose a unitary matrix: "
      num x = showFFloat (Just 6) x ""
  checkColumns prefix num [(showClosedAt body lTy v, Map.map toComplex col) | (v, col) <- columns]

-- >>> unitaryColumns False BTyUnit [(PBValUnit, Map.singleton PBValUnit 1)]
-- Right ()

-- >>> unitaryClauses False BTyUnit BTyUnit [(ValUnit, ExpVal ValUnit)]
-- Right ()
-- >>> let image1 = ExpPlus [ExpScale 0.8 (ExpVal (ValLInj ValUnit)), ExpScale (-0.6) (ExpVal (ValRInj ValUnit))]
-- >>> let reflectionClauses = [(ValLInj ValUnit, image0), (ValRInj ValUnit, image1)]
-- >>> unitaryClauses False qubit qubit reflectionClauses
-- Right ()
-- >>> unitaryClauses False qubit qubit [(ValLInj ValUnit, ExpVal (ValLInj ValUnit)), (ValRInj ValUnit, ExpVal (ValLInj ValUnit))]
-- Left "Orthogonal Check: Missing patterns for: [1]"
-- >>> unitaryClauses False qubit qubit [(ValLInj ValUnit, image0), (ValRInj ValUnit, image0)]
-- Left "Orthogonal Check: The given scales cannot compose a unitary matrix: the columns of the clauses for 0 and 1 are not orthogonal, the modulus of their inner product is 1.000000"
-- >>> let qubitPlusQubit = BTySum qubit qubit
-- >>> let exit0 = ValLInj (ValLInj ValUnit)
-- >>> let exit1 = ValLInj (ValRInj ValUnit)
-- >>> let back0 = ValRInj (ValLInj ValUnit)
-- >>> let back1 = ValRInj (ValRInj ValUnit)
-- >>> let exitClauses = [(exit0, ExpPlus [ExpScale 0.6 (ExpVal exit1), ExpScale 0.8 (ExpVal back1)]), (exit1, ExpPlus [ExpScale 0.6 (ExpVal exit0), ExpScale 0.8 (ExpVal back0)])]
-- >>> let backClauses = [(back0, ExpPlus [ExpScale (-0.8) (ExpVal exit1), ExpScale 0.6 (ExpVal back1)]), (back1, ExpPlus [ExpScale (-0.8) (ExpVal exit0), ExpScale 0.6 (ExpVal back0)])]
-- >>> unitaryClauses True qubitPlusQubit qubitPlusQubit (exitClauses ++ backClauses)
-- Right ()

-- Generate the constructor patterns needed to cover a supported base type.
genPats :: BaseType -> Result [Value]
genPats BTyZero = return []
genPats BTyUnit = return [ValUnit]
genPats BTyInt = return [ValInt 0, ValSuc (ValAnn (ValVar "_") BTyInt)]
genPats (BTyList ty) = return [ValEmpty, ValCons (ValAnn (ValVar "_") ty) (ValAnn (ValVar "_") (BTyList ty))]
genPats (BTySum lt rt) = return [ValLInj (ValAnn (ValVar "_") lt), ValRInj (ValAnn (ValVar "_") rt)]
genPats (BTyProd lt rt) = return [ValPair (ValAnn (ValVar "_") lt) (ValAnn (ValVar "_") rt)]
genPats (BTyMu v ty) = Left $ moduleName ++ "Unsupported iso pattern type: " ++ show (BTyMu v ty)
genPats (BTyVar v) = Left $ moduleName ++ "Unsupported iso pattern type: " ++ show (BTyVar v)

-- >>> genPats BTyUnit
-- Right [unit]
-- >>> genPats (BTySum BTyUnit BTyInt)
-- Right [left _,right _]
-- >>> genPats BTyInt
-- Right [0,suc _]
-- >>> genPats (BTyVar "a")
-- Left "Orthogonal Check: Unsupported iso pattern type: a"

-- Compare two binary patterns and refine the first component that differs.
reconcile2 :: (Value -> Value -> Value) -> (Value, Value) -> (Value, Value) -> Result (Maybe ([Value], [Value]))
reconcile2 f (v1,v1') (v2,v2') = do
  ps1 <- reconcile v1 v2
  case ps1 of
    Just ([], []) -> do
      r <- reconcile v1' v2'
      case r of
        Just (pats, vs) -> return $ Just ([f v1 p | p <- pats], [f v2 p | p <- vs])
        Nothing -> return Nothing
    Just (pats, vs) -> return $ Just ([f p v1' | p <- pats], [f p v2' | p <- vs])
    Nothing -> return Nothing

-- >>> reconcile2 ValPair (ValUnit, ValAnn (ValVar "y") qubit) (ValUnit, ValLInj ValUnit)
-- Right (Just ([<unit, left _>,<unit, right _>],[<unit, left unit>]))

-- Compare payload patterns and restore their common outer constructor.
reconcile1 :: (Value -> Value) -> Value -> Value -> Result (Maybe ([Value], [Value]))
reconcile1 f v1 v1' = do
  ps <- reconcile v1 v1'
  case ps of
    Just (pats, vs) -> return $ Just ([f p | p <- pats], [f p | p <- vs])
    Nothing -> return Nothing

-- >>> reconcile1 ValLInj (ValAnn (ValVar "x") qubit) (ValRInj ValUnit)
-- Right (Just ([left left _,left right _],[left right unit]))

-- Refine compatible patterns to compare their coverage, or report incompatible tags.
reconcile :: Value -> Value -> Result (Maybe ([Value], [Value]))
reconcile v1 v2 | v1 == v2 = return $ Just ([], [])
reconcile (ValAnn (ValVar _) _) (ValAnn (ValVar _) _) = return $ Just ([], [])
reconcile (ValAnn (ValVar _) ty) v = genPats ty >>= \ps -> return $ Just (ps, [v])
reconcile p (ValAnn (ValVar _) ty) = genPats ty >>= \vs -> return $ Just ([p], vs)
reconcile (ValCons v1 v1') (ValCons v2 v2') = reconcile2 ValCons (v1,v1') (v2,v2')
reconcile (ValLInj v1) (ValLInj v2) = reconcile1 ValLInj v1 v2
reconcile (ValRInj v1) (ValRInj v2) = reconcile1 ValRInj v1 v2
reconcile (ValPair v1 v1') (ValPair v2 v2') = reconcile2 ValPair (v1,v1') (v2,v2')
reconcile (ValSuc v1) (ValSuc v2) = reconcile1 ValSuc v1 v2
reconcile (ValSuc _) (ValInt 0) = return Nothing
reconcile (ValSuc v1) (ValInt n) = reconcile1 ValSuc v1 (ValInt (n-1))
reconcile (ValAnn v1 _) v2 = reconcile v1 v2
reconcile v1 (ValAnn v2 _) = reconcile v1 v2
reconcile _ _ = return Nothing

-- >>> reconcile ValUnit ValUnit
-- Right (Just ([],[]))
-- >>> reconcile (ValLInj ValUnit) (ValRInj ValUnit)
-- Right Nothing
-- >>> reconcile (ValAnn (ValVar "x") qubit) (ValLInj ValUnit)
-- Right (Just ([left _,right _],[left unit]))
-- >>> reconcile (ValLInj (ValAnn (ValVar "x") qubit)) (ValLInj (ValRInj ValUnit))
-- Right (Just ([left left _,left right _],[left right unit]))

-- Compare required and supplied pattern coverage, refusing missing or duplicate cases.
odPats :: Seq Value -> Seq Value -> Result Bool
odPats Empty Empty = return True
odPats ps@(_ :<| _) Empty = Left $ moduleName ++ "Missing patterns for: " ++ show (toList ps)
odPats Empty vs@(_ :<| _) = Left $ moduleName ++ "Duplicate patterns: " ++ show (toList vs)
odPats (p :<| ps) (v :<| vs) = do
  r <- reconcile p v
  case r of
    Just (ps', vs') -> odPats (ps >< (fromList ps')) (vs >< (fromList vs'))
    Nothing | ps == Empty && vs == Empty ->
              Left $ moduleName ++ "Missing patterns for: " ++ show p
    Nothing | ps == Empty -> Left $ moduleName ++ "Duplicate patterns: " ++ show (toList vs)
    Nothing | vs == Empty -> Left $ moduleName ++ "Missing patterns for: " ++ show (toList ps)
    Nothing -> odPats (ps :|> p) (v <| vs)

-- >>> odPats (fromList [ValUnit]) (fromList [ValUnit])
-- Right True
-- >>> odPats (fromList [ValLInj (ValAnn (ValVar "_") BTyUnit), ValRInj (ValAnn (ValVar "_") BTyUnit)]) (fromList [ValLInj ValUnit])
-- Left "Orthogonal Check: Missing patterns for: [left unit]"
-- >>> odPats (fromList [ValUnit]) (fromList [ValUnit, ValUnit])
-- Left "Orthogonal Check: Duplicate patterns: [unit]"

-- Check that supplied patterns decompose the given input type.
odVals :: BaseType -> [Value] -> Result [Value]
odVals ty vals = do
  pats <- genPats ty
  _ <- odPats (fromList pats) (fromList vals)
  return vals

-- >>> odVals qubit [ValLInj ValUnit, ValRInj ValUnit]
-- Right [left unit,right unit]
-- >>> odVals qubit [ValLInj ValUnit]
-- Left "Orthogonal Check: Missing patterns for: [left unit]"
-- >>> odVals qubit [ValAnn (ValVar "x") qubit, ValLInj ValUnit]
-- Left "Orthogonal Check: Duplicate patterns: [left unit]"
-- >>> odVals BTyInt [ValInt 0, ValSuc (ValAnn (ValVar "n") BTyInt)]
-- Right [0,suc n]

-- For expressions, it has two modes:
--
-- 1. if no expression uses scale or plus, then all of them together compose a
-- set that needs to be checked
-- 2. if any of them uses scale and plus, then all of them must use scale or
-- plus, and they have to identical.
valOfExp :: Exp -> [(Scale, Value)]
valOfExp (ExpVal v) = [(1, eraseName v)] where
  -- Erase variable names through list, tag, pair and annotation constructors.
  eraseName (ValVar _) = ValVar "_"
  eraseName (ValCons v1 v2) = ValCons (eraseName v1) (eraseName v2)
  eraseName (ValLInj v1) = ValLInj (eraseName v1)
  eraseName (ValRInj v1) = ValRInj (eraseName v1)
  eraseName (ValPair v1 v2) = ValPair (eraseName v1) (eraseName v2)
  eraseName (ValAnn v1 ty) = ValAnn (eraseName v1) ty
  eraseName (ValSuc v1) = ValSuc (eraseName v1)
  eraseName v1 = v1
valOfExp (ExpLet _ _ _ b) = valOfExp b
valOfExp (ExpScale s e) = map (\(s',v) -> (s'*s,v)) $ valOfExp e
valOfExp (ExpPlus es) = foldl (++) [] (map valOfExp es)

-- >>> valOfExp (ExpVal (ValVar "x"))
-- [(1.0 :+ 0.0,_)]
-- >>> valOfExp (ExpPlus [ExpScale 0.6 (ExpVal (ValLInj (ValVar "y"))), ExpScale 0.8 (ExpVal (ValRInj (ValVar "y")))])
-- [(0.6 :+ 0.0,left _),(0.8 :+ 0.0,right _)]

-- make sure there is no nested plus
-- Refuse nested sums in the inherited decomposition check.
checkPlus :: Bool -> Exp -> Result Exp
checkPlus _ (ExpVal v) = return (ExpVal v)
checkPlus b (ExpLet p i p' e) = checkPlus b e >>= return . (ExpLet p i p')
checkPlus b (ExpScale s e) = checkPlus b e >>= return . (ExpScale s)
checkPlus True (ExpPlus es) = Left $ moduleName ++ "Nested sum expressions are disallowed: " ++ show (ExpPlus es)
checkPlus False (ExpPlus es) = mapM (checkPlus True) es >>= return . ExpPlus

-- >>> checkPlus False (ExpPlus [ExpVal ValUnit, ExpVal ValUnit])
-- Right (unit + unit)
-- >>> checkPlus False (ExpPlus [ExpVal ValUnit, ExpPlus [ExpVal ValUnit]])
-- Left "Orthogonal Check: Nested sum expressions are disallowed: (unit)"

-- Check the inherited clauses' scalar arrays and collect their output patterns.
collectVals :: [[(Scale, Value)]] -> Result [Value]
collectVals [] = Left $ moduleName ++ "Empty clause set in an iso is meaningless!"
collectVals clauses
  | all isSingleton clauses =
    if all (\(s, _) -> abs (magnitude s - 1) <= 1e-5) (concat clauses)
    then return $ map snd $ concat clauses
    else Left $ moduleName ++ "The given scales cannot compose a unitary matrix: " ++ show sortedScales
  | sameLength clauses =
    if isSame && isUnit
    -- impossible: the first equation refuses an empty clause set, so sortedValss has an element.
    then return $ head sortedValss
    else if isSame
         then Left $ moduleName ++ "The given scales cannot compose a unitary matrix: " ++ show sortedScales
         else Left $ moduleName ++ "When using s1 * e1 + s2 * e2 + ..., " ++
              "every clause must have the same set of expressions, given " ++
              show sortedValss
  | otherwise = Left $ moduleName ++ "When using s1 * e1 + s2 * e2 + ..., " ++
    "every clause must have the same set of expressions, given " ++
    show sortedValss where
      -- Test whether an output column has exactly one represented term.
      isSingleton [_] = True
      isSingleton _ = False

      -- Check that every column has the same number of represented terms.
      sameLength [] = True
      sameLength (vs1:vs) = all (\vs' -> length vs1 == length vs') vs

      -- Order output terms by value before comparing inherited clauses.
      sortCaluse vs = sortBy (\(_, a) (_, b) -> compare a b) vs

      -- Test whether every list entry equals the first entry.
      allEqual [] = True
      allEqual (a:as) = all (\b -> a == b) as

      sortedClauses = map sortCaluse clauses
      sortedValss = map (map snd) sortedClauses
      sortedScales = map (map fst) sortedClauses

      isSame = allEqual sortedValss
      isUnit = isUnitary (fromLists sortedScales)

-- >>> collectVals []
-- Left "Orthogonal Check: Empty clause set in an iso is meaningless!"
-- >>> collectVals [[(1, ValLInj ValUnit)], [(1, ValRInj ValUnit)]]
-- Right [left unit,right unit]
-- >>> collectVals [[(0.6, ValLInj ValUnit), (0.8, ValRInj ValUnit)], [(0.8, ValLInj ValUnit), (-0.6, ValRInj ValUnit)]]
-- Right [left unit,right unit]
-- >>> collectVals [[(0.6, ValLInj ValUnit), (0.8, ValRInj ValUnit)], [(0.6, ValLInj ValUnit), (0.8, ValRInj ValUnit)]]
-- Left "Orthogonal Check: The given scales cannot compose a unitary matrix: [[0.6 :+ 0.0,0.8 :+ 0.0],[0.6 :+ 0.0,0.8 :+ 0.0]]"
-- >>> collectVals [[(0.6, ValLInj ValUnit), (0.8, ValRInj ValUnit)], [(1, ValLInj ValUnit)]]
-- Left "Orthogonal Check: When using s1 * e1 + s2 * e2 + ..., every clause must have the same set of expressions, given [[left unit,right unit],[left unit]]"

-- Check inherited expression decomposition and the coverage of its output patterns.
odExps :: BaseType -> [Exp] -> Result [Exp]
odExps ty exps = do
  exps' <- mapM (checkPlus False) exps
  let vals = map valOfExp exps'
  vs <- collectVals vals
  _ <- odVals ty vs
  return exps

-- >>> odExps qubit [ExpVal (ValLInj (ValAnn (ValVar "x") BTyUnit)), ExpVal (ValRInj (ValAnn (ValVar "x") BTyUnit))]
-- Right [left x,right x]
-- >>> odExps qubit [ExpVal (ValLInj ValUnit), ExpVal (ValLInj ValUnit)]
-- Left "Orthogonal Check: Missing patterns for: right _"
