-- | Evaluate clauses on closed values and add their weighted outputs.
-- A coherent trace eliminates one returning basis value at a time.

module Interp (interp, interpDefsPg, interpEnv, applyIso, elimDefsPg, matchesPattern) where

import Columns (checkTraceColumns)
import Syntax
import Data.List (sortBy, dropWhileEnd)
import qualified Data.Map.Strict as Map
import Expand (expandType)
import Numeric (showFFloat)

-- The prefix attached to interpretation refusals.
moduleName :: String
moduleName = "Interpreter: "

-- >>> moduleName
-- "Interpreter: "

-- Evaluate the final program with its source definitions available by name.
interpDefsPg :: (Definitions, Program) -> Result ProgramValue
interpDefsPg (defs, pg) = do
  let vars = map fst defs
  let bodies = map snd defs
  let env = extendIsoRecEnv vars bodies emptyEnv
  interpEnv env pg

-- >>> interpDefsPg ([], PgTm TmUnit)
-- Right 1.0 :+ 0.0 * unit
-- >>> let flipClauses = [(ValLInj ValUnit, ExpVal (ValRInj ValUnit)), (ValRInj ValUnit, ExpVal (ValLInj ValUnit))]
-- >>> interpDefsPg ([("X", IsoValue flipClauses)], PgTm (TmIsoApp (IsoVar "X") (TmLInj TmUnit)))
-- Right 1.0 :+ 0.0 * right unit
-- >>> readFile "examples/loops/clauses/flip.iso" >>= print . (\text -> Run.check text >>= interpDefsPg)
-- Right {left unit <-> (((-1.0) :+ 0.0) * left unit); right unit <-> (((-1.0) :+ 0.0) * right unit)}
-- >>> readFile "examples/loops/clauses/rus.iso" >>= print . (\text -> Run.check text >>= interpDefsPg)
-- Right {left unit <-> ((1.0 :+ 0.0) * right unit); right unit <-> ((1.0 :+ 0.0) * left unit)}

-- Evaluate a program with no names initially in scope.
interp :: Program -> Result ProgramValue
interp pg = interpEnv emptyEnv pg

-- >>> interp (PgTm TmUnit)
-- Right 1.0 :+ 0.0 * unit
-- >>> interp (PgTm (TmVar "x"))
-- Left "Interpreter: Cannot find the value x"
-- >>> interp (PgIs (IsoValue [(ValUnit, ExpVal ValUnit)]))
-- Right {unit <-> unit}

-- Evaluate the final term or source iso in the supplied environment.
interpEnv :: ValEnv -> Program -> Result ProgramValue
interpEnv env (PgTm tm) = do
  v <- (interpTm env tm)
  return (PQ v)
interpEnv env (PgIs iso) = do
  v <- interpIso env iso
  return (PI v)

-- >>> interpEnv (ExtendBaseVEnv "x" [(0.6, PBValUnit)] EmptyVEnv) (PgTm (TmLInj (TmVar "x")))
-- Right 0.6 :+ 0.0 * left unit
-- >>> interpEnv EmptyVEnv (PgTm (TmPair (TmInt 1) TmUnit))
-- Right 1.0 :+ 0.0 * <1, unit>

-- Interpretation of Terms
-- Evaluate a term as a weighted sum of closed values.
interpTm :: ValEnv -> Term -> Result EntangledValue
interpTm _ TmUnit = return [(1, PBValUnit)]
interpTm _ (TmInt n) = return [(1, PBValInt n)]
interpTm env (TmSuc tm) = do
  values <- interpTm env tm
  mapM successor values
  where
    -- Increment an integer component, refusing overflow or a noninteger value.
    successor (s, PBValInt n)
      | n < maxBound = return (s, PBValInt (n + 1))
      | otherwise = Left $ moduleName ++ "Integer successor exceeds maxBound :: Int"
    successor (_, v) = Left $ moduleName ++ "Integer successor received " ++ show v
interpTm _ TmEmpty = return [(1, PBValEmpty)]
interpTm env (TmCons v vs) = do
  v' <- interpTm env v
  vs' <- interpTm env vs
  return $ distrib2 PBValCons v' vs'
interpTm env (TmVar var) = lookupBase env var
interpTm env (TmLInj tm) = do
  v <- interpTm env tm
  return $ distrib1 PBValLeft v
interpTm env (TmRInj tm) = do
  v <- interpTm env tm
  return $ distrib1 PBValRight v
interpTm env (TmPair t1 t2) = do
  v1 <- interpTm env t1
  v2 <- interpTm env t2
  return $ distrib2 PBValPair v1 v2
interpTm env (TmIsoApp iso tm) = do
  fun <- interpIso env iso
  arg <- interpTm env tm
  applyIso fun arg
interpTm env (TmLet pat rhs body) = do
  vRhs <- interpTm env rhs
  patternValue <- patToVal pat
  patternMatchEnt env [(patternValue, flip interpTm $ body)] vRhs
interpTm env (TmScale s tm) = scaleEnt s <$> interpTm env tm
interpTm env (TmPlus tms) = foldl mergeEnt [] <$> mapM (interpTm env) tms
interpTm env (TmAnn tm _) = interpTm env tm

-- >>> interpTm EmptyVEnv TmUnit
-- Right [(1.0 :+ 0.0,unit)]
-- >>> interpTm (ExtendBaseVEnv "x" [(0.6, PBValUnit), (0.8, PBValInt 1)] EmptyVEnv) (TmPair (TmVar "x") (TmInt 2))
-- Right [(0.6 :+ 0.0,<unit, 2>),(0.8 :+ 0.0,<1, 2>)]
-- >>> interpTm EmptyVEnv (TmLet (PtMultiVar ["a", "b"]) (TmPair TmUnit (TmInt 2)) (TmPair (TmVar "b") (TmVar "a")))
-- Right [(1.0 :+ 0.0,<2, unit>)]
-- >>> let image0 = ExpPlus [ExpScale 0.6 (ExpVal (ValLInj ValUnit)), ExpScale 0.8 (ExpVal (ValRInj ValUnit))]
-- >>> let image1 = ExpPlus [ExpScale 0.8 (ExpVal (ValLInj ValUnit)), ExpScale (-0.6) (ExpVal (ValRInj ValUnit))]
-- >>> let reflectionClauses = [(ValLInj ValUnit, image0), (ValRInj ValUnit, image1)]
-- >>> interpTm EmptyVEnv (TmIsoApp (IsoValue reflectionClauses) (TmLInj TmUnit))
-- Right [(0.6 :+ 0.0,left unit),(0.8 :+ 0.0,right unit)]

-- Interpretation of Isos
-- Evaluate a checked source iso as clauses with their environment or an iso lambda.
interpIso :: ValEnv -> Iso -> Result ProgramIsoValue
interpIso env (IsoValue ps) = do
  let pats = map fst ps
  let exps = map snd ps
  pats' <- interpPats env pats
  return (PIValBase (zip pats' exps) env)
interpIso env (IsoVar var) = lookupIso env var
interpIso env (IsoLam var _ _ body) = return (PIValLam var body env)
interpIso env (IsoApp lhs rhs) = do
  lval <- interpIso env lhs
  rval <- interpIso env rhs
  applyIsoLam lval rval
interpIso _ (IsoFix var lTy rTy body) =
  Left $ moduleName ++ "Untyped fix iso " ++ show (IsoFix var lTy rTy body) ++ " cannot be evaluated!"
interpIso env (IsoAnn (IsoFix var lTy rTy body) otype) =
  interpIso newEnv (IsoVar res) where
    res = uniqueName env
    body' = translateFix res var lTy rTy body otype
    newEnv = extendIsoRecEnv [res] [body'] env
interpIso _ (IsoTrace iso) =
  Left $ moduleName ++ "Untyped trace iso " ++ show (IsoTrace iso) ++ " cannot be evaluated!"
interpIso env (IsoAnn (IsoTrace iso) _) = fst <$> traceElim env iso
interpIso env (IsoAnn iso (ITyBase a b))
  | isCombinator iso = do
      inputs <- expandType a
      action <- combinatorAction env iso b
      rows <- mapM (\s -> do es <- action s; e <- closedExpression es; return (s, e)) inputs
      return (PIValBase rows EmptyVEnv)
interpIso env (IsoAnn iso _) = interpIso env iso
interpIso _ iso = Left $ moduleName ++ "A combinator needs its checked type: " ++ show iso

-- Recognize the four reversible combinators that are evaluated from their children.
isCombinator :: Iso -> Bool
isCombinator (IsoSeq _ _) = True
isCombinator (IsoSum _ _) = True
isCombinator (IsoTensor _ _) = True
isCombinator (IsoDagger _) = True
isCombinator _ = False

-- Compute one output column, preserving amplitudes through composition and tensor.
combinatorAction :: ValEnv -> Iso -> BaseType -> Result (ProgramBaseValue -> Result EntangledValue)
combinatorAction env (IsoSeq f g) _ = do
  fv <- interpIso env f
  gv <- interpIso env g
  return (\s -> applyIso fv [(1, s)] >>= applyIso gv)
combinatorAction env (IsoSum f g) _ = do
  fv <- interpIso env f
  gv <- interpIso env g
  return (\s -> case s of
    PBValLeft x -> map (\(c, v) -> (c, PBValLeft v)) <$> applyIso fv [(1, x)]
    PBValRight y -> map (\(c, v) -> (c, PBValRight v)) <$> applyIso gv [(1, y)]
    _ -> Left $ moduleName ++ "A direct sum expects a tagged input")
combinatorAction env (IsoTensor f g) _ = do
  fv <- interpIso env f
  gv <- interpIso env g
  return (\s -> case s of
    PBValPair x y -> distrib2 PBValPair <$> applyIso fv [(1, x)] <*> applyIso gv [(1, y)]
    _ -> Left $ moduleName ++ "A tensor expects a pair input")
combinatorAction env (IsoDagger f) b = do
  fv <- interpIso env f
  inputs <- expandType b
  columns <- mapM (\s -> do es <- applyIso fv [(1, s)]; return (s, es)) inputs
  return (\t -> return [(conjugate c, s) | (s, es) <- columns, (c, v) <- es, v == t])
combinatorAction _ iso _ = Left $ moduleName ++ "Expected a reversible combinator, got " ++ show iso

-- Turn a computed column into a closed clause expression.
closedExpression :: EntangledValue -> Result Exp
closedExpression terms = ExpPlus <$> mapM term terms where
  -- Convert one weighted closed value to its scaled source expression.
  term (c, v) = ExpScale c . ExpVal <$> toValue v

-- >>> interpIso EmptyVEnv (IsoValue [(ValVar "x", ExpVal (ValVar "x"))])
-- Right {x <-> x}
-- >>> interpIso EmptyVEnv (IsoVar "X")
-- Left "Interpreter: Cannot find the iso X"
-- >>> interpIso EmptyVEnv (IsoTrace (IsoVar "B"))
-- Left "Interpreter: Untyped trace iso trace B cannot be evaluated!"
-- >>> interpIso EmptyVEnv (IsoLam "f" BTyUnit BTyUnit (IsoVar "f"))
-- Right \f -> f

-- Expand an annotated fixpoint into a recursively bound iso body.
translateFix :: String -> String -> BaseType -> BaseType -> Iso -> IsoType -> Iso
translateFix res var lTy rTy body ty =
  makeIsoLam body' baseVar vars ty where
    baseVar = newName res
    vars = genBinds baseVar ty
    rator = IsoLam var lTy rTy body
    rand = makeIsoApp (IsoVar res) vars
    body' = makeIsoApp (IsoApp rator rand) vars

-- >>> let unitToUnit = ITyBase BTyUnit BTyUnit
-- >>> translateFix "id_0" "f" BTyUnit BTyUnit (IsoVar "f") unitToUnit
-- {_id_0 <-> let _id_0 = [\f :: (Unit <-> Unit) ->f id_0] _id_0 in _id_0}

-- Generate one parameter name for each higher-order iso argument.
genBinds :: String -> IsoType -> [String]
genBinds _ (ITyBase _ _) = []
genBinds base (ITyFun _ _ b) = newId : genBinds newId b where
  newId = newName base

-- >>> genBinds "_r" unitToUnit
-- []
-- >>> genBinds "_r" (ITyFun BTyUnit BTyUnit (ITyFun BTyInt BTyInt unitToUnit))
-- ["__r","___r"]

-- Apply an iso to the named iso arguments in their listed order.
makeIsoApp :: Iso -> [String] -> Iso
makeIsoApp iso vars = foldl (\acc var -> (IsoApp acc (IsoVar var))) iso vars

-- >>> makeIsoApp (IsoVar "F") []
-- F
-- >>> makeIsoApp (IsoVar "F") ["a", "b"]
-- [[F a] b]

-- Wrap an iso body with the parameters determined by its type.
makeIsoLam :: Iso -> String -> [String] -> IsoType -> Iso
-- At bottom, we need an extra iso that looks like:
-- {
--   v <-> let out = (((\f -> w) (res f1 ...)) f1 ...) v in out
-- }
makeIsoLam body baseVar [] (ITyBase _ _) =
  IsoValue [(ValVar baseVar,
             ExpLet (PtSingleVar baseVar) body (PtSingleVar baseVar)
             (ExpVal (ValVar baseVar)))]
makeIsoLam body baseVar (var:vars) (ITyFun lTy rTy bodyTy) =
  IsoLam var lTy rTy (makeIsoLam body baseVar vars bodyTy)
makeIsoLam _ _ vars ty =
  -- impossible: translateFix, the only caller, makes one variable per arrow of the type (genBinds).
  error $ moduleName ++ "variable list " ++ show vars ++ " and iso type " ++ show ty ++ " mismatch!"

-- >>> makeIsoLam (IsoVar "body") "_r" [] unitToUnit
-- {_r <-> let _r = body _r in _r}
-- >>> makeIsoLam (IsoVar "body") "_r" ["f"] (ITyFun BTyUnit BTyUnit (ITyBase BTyInt BTyInt))
-- \f :: (Unit <-> Unit) ->{_r <-> let _r = body _r in _r}

-- Loop elimination for trace
-- A row of the clause table: the closed outputs of one closed input, with their
-- scales.
type Row = Map.Map ProgramBaseValue Scale

-- The clause table, in the enumeration order of the closed inputs.
type ClauseTable = [(ProgramBaseValue, Row)]

-- Run the elimination for `trace iso`.  The body iso must be annotated with a type
-- (a + c) <-> (b + c).  Return the clause iso of type a <-> b, together with a
-- transcript of the elimination.
--
-- Inputs and outputs of the form `left x` are exit patterns, those of the form
-- `right q` are back patterns.  The back patterns are eliminated one at a time,
-- in enumeration order. Near unit modulus, a back pattern is deleted only when
-- it is unreachable from the other represented rows; a coupled pivot is refused.
traceElim :: ValEnv -> Iso -> Result (ProgramIsoValue, [String])
traceElim env iso@(IsoAnn _ (ITyBase inTy@(BTySum a _) outTy@(BTySum b _))) = do
  isoVal <- interpIso env iso
  inputs <- expandType inTy
  table <- mapM (clauseRow isoVal) inputs
  let backs = [v | v@(PBValRight _) <- inputs]
      showIn = showClosedAt True inTy
      showOut = showClosedAt True outTy
  (table', steps) <- elimBacks showIn showOut 1 (length backs) backs table
  checkTraceColumns [(showIn v, Map.map toComplex col) | (v, col) <- table']
  clauses <- mapM exitClause table'
  let before = "clause table before elimination:" : showTable "->" showIn (showRow showOut) table
      final = "final clause iso:" :
              showTable "<->" (showClosedAt False a . stripLeft) (showRow (showClosedAt False b . stripLeft))
              table'
  return (PIValBase clauses EmptyVEnv, before ++ steps ++ final)
traceElim _ iso =
  Left $ moduleName ++ "trace: the body " ++ show iso ++
  " is not annotated with a type (a + c) <-> (b + c)"

-- >>> fmap fst (traceElim EmptyVEnv (IsoVar "B"))
-- Left "Interpreter: trace: the body B is not annotated with a type (a + c) <-> (b + c)"
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> let qubitToQubit = ITyBase qubit qubit
-- >>> fmap fst (traceElim EmptyVEnv (IsoAnn (IsoValue flipClauses) qubitToQubit))
-- Right {unit <-> ((1.0 :+ 0.0) * unit)}
-- >>> either putStrLn (putStr . unlines . snd) (traceElim EmptyVEnv (IsoAnn (IsoValue flipClauses) qubitToQubit))
-- clause table before elimination:
--   exit unit -> back unit
--   back unit -> exit unit
-- step 1 of 1: eliminate back unit
--   self-loop d = 0
--   factor 1/(1-d) = 1
--   remaining clause system:
--     exit unit -> exit unit
-- final clause iso:
--   unit <-> unit

-- The row of one closed input: apply the body to it.
clauseRow :: ProgramIsoValue -> ProgramBaseValue -> Result (ProgramBaseValue, Row)
clauseRow isoVal v = do
  out <- applyIso isoVal [(1, v)]
  return (v, Map.fromListWith (+) [(y, s) | (s, y) <- out])

-- >>> clauseRow (PIValBase [(PBValVar "x", ExpVal (ValVar "x"))] EmptyVEnv) PBValUnit
-- Right (unit,fromList [(unit,1.0 :+ 0.0)])
-- >>> let zero = PBValLeft PBValUnit
-- >>> let one = PBValRight PBValUnit
-- >>> let reflectionValue = PIValBase [(zero, image0), (one, image1)] EmptyVEnv
-- >>> clauseRow reflectionValue zero
-- Right (left unit,fromList [(left unit,0.6 :+ 0.0),(right unit,0.8 :+ 0.0)])
-- >>> clauseRow (PIValBase [(zero, ExpVal ValUnit)] EmptyVEnv) one
-- Left "Interpreter: Invalid pattern: no match for the value right unit"

-- Eliminate the given back patterns, one after the other.
elimBacks :: (ProgramBaseValue -> String) -> (ProgramBaseValue -> String) -> Int -> Int ->
             [ProgramBaseValue] -> ClauseTable -> Result (ClauseTable, [String])
elimBacks _ _ _ _ [] table = return (table, [])
elimBacks showIn showOut n total (q:qs) table = do
  (table', d, factor) <- elimStep q table
  (rest, more) <- elimBacks showIn showOut (n + 1) total qs table'
  let header = "step " ++ show n ++ " of " ++ show total ++ ": eliminate " ++ showIn q
      loop = "  self-loop d = " ++ showScalar d
      fac = case factor of
        Just f -> "  factor 1/(1-d) = " ++ showScalar f
        Nothing -> "  factor 1/(1-d): " ++ showIn q ++
                   " is unreachable from the other represented rows, its row is deleted"
  return (rest, [header, loop, fac, "  remaining clause system:"] ++
                 map ("  " ++) (showTable "->" showIn (showRow showOut) table') ++ more)

-- >>> elimBacks showBase showBase 1 0 [] []
-- Right ([],[])
-- >>> let reflectionTable = [(zero, Map.fromList [(zero, 0.6), (one, 0.8)]), (one, Map.fromList [(zero, 0.8), (one, -0.6)])]
-- >>> either putStrLn (putStr . unlines . snd) (elimBacks showBase showBase 1 1 [one] reflectionTable)
-- step 1 of 1: eliminate right unit
--   self-loop d = -3/5
--   factor 1/(1-d) = 5/8
--   remaining clause system:
--     left unit -> left unit

-- Eliminate one back pattern.  Return the new table, the self-loop weight d of
-- the pattern, and the factor 1/(1-d), or Nothing when no other represented row reaches it.
elimStep :: ProgramBaseValue -> ClauseTable -> Result (ClauseTable, Scale, Maybe Scale)
elimStep q table = case lookup q table of
  Nothing -> Left $ moduleName ++ "trace: no row for the back pattern " ++ showBase q
  Just rq ->
    let d = Map.findWithDefault 0 q rq
        others = [(k, r) | (k, r) <- table, k /= q]
    in if magnitude d >= 1 - 1e-9
       then do
         -- Refuse uncertain division; delete only a represented zero incoming column.
         others' <- mapM (dropDead q) others
         return (others', d, Nothing)
       else
         let f = 1 / (1 - d)
             rq' = Map.map (* f) (Map.delete q rq)
             -- Substitute the selected return row into one remaining input row.
             subst (k, r) = case Map.lookup q r of
               Nothing -> (k, r)
               Just s -> (k, Map.unionWith (+) (Map.delete q r) (Map.map (* s) rq'))
         in return (map subst others, d, Just f)

-- >>> elimStep one []
-- Left "Interpreter: trace: no row for the back pattern right unit"
-- >>> elimStep one [(zero, Map.fromList [(one, 1)]), (one, Map.fromList [(zero, 1)])]
-- Right ([(left unit,fromList [(left unit,1.0 :+ 0.0)])],0.0 :+ 0.0,Just (1.0 :+ 0.0))
-- >>> elimStep one reflectionTable
-- Right ([(left unit,fromList [(left unit,1.0 :+ 0.0)])],(-0.6) :+ (-0.0),Just (0.6249999999999999 :+ 0.0))
-- >>> elimStep one [(zero, Map.fromList [(zero, 1)]), (one, Map.fromList [(one, 1)])]
-- Right ([(left unit,fromList [(left unit,1.0 :+ 0.0)])],1.0 :+ 0.0,Nothing)
-- >>> elimStep one [(zero, Map.fromList [(one, 1e-7)]), (one, Map.fromList [(one, 0.999999999999995)])]
-- Left "Interpreter: trace: numerical refusal: near-unit pivot for the back pattern right unit is coupled; Double cannot certify elimination"
-- >>> elimStep one [(zero, Map.fromList [(zero, 1), (one, 0)]), (one, Map.fromList [(one, 0.999999999999995)])]
-- Right ([(left unit,fromList [(left unit,1.0 :+ 0.0)])],0.999999999999995 :+ 0.0,Nothing)

-- Remove a near-unit pattern's incoming term only when its coefficient is exactly zero.
dropDead :: ProgramBaseValue -> (ProgramBaseValue, Row) -> Result (ProgramBaseValue, Row)
dropDead q (k, r) =
  let s = Map.findWithDefault 0 q r
  in if s == 0
     then return (k, Map.delete q r)
     else Left $ moduleName ++ "trace: numerical refusal: near-unit pivot for the back pattern " ++
          showBase q ++ " is coupled; Double cannot certify elimination"

-- >>> dropDead one (zero, Map.fromList [(zero, 1), (one, 0)])
-- Right (left unit,fromList [(left unit,1.0 :+ 0.0)])
-- >>> dropDead one (zero, Map.fromList [(one, 0.5)])
-- Left "Interpreter: trace: numerical refusal: near-unit pivot for the back pattern right unit is coupled; Double cannot certify elimination"
-- >>> dropDead one (zero, Map.fromList [(one, 1e-7)])
-- Left "Interpreter: trace: numerical refusal: near-unit pivot for the back pattern right unit is coupled; Double cannot certify elimination"
-- >>> dropDead one (zero, Map.fromList [(one, 0 :+ 1e-300)])
-- Left "Interpreter: trace: numerical refusal: near-unit pivot for the back pattern right unit is coupled; Double cannot certify elimination"

-- The clause of the result iso for an exit input.
exitClause :: (ProgramBaseValue, Row) -> Result (ProgramBaseValue, Exp)
exitClause (PBValLeft x, row) = do
  terms <- mapM term [(y, s) | (y, s) <- Map.toList row, magnitude s >= 1e-12]
  return (x, ExpPlus terms)
  where
    -- Remove the external tag from one surviving weighted output.
    term (PBValLeft y, s) = ExpScale s . ExpVal <$> toValue y
    term (y, _) = Left $ moduleName ++ "trace: the back pattern " ++ showBase y ++
                  " is left after elimination"
exitClause (k, _) =
  Left $ moduleName ++ "trace: the back pattern " ++ showBase k ++ " is left after elimination"

-- >>> exitClause (PBValLeft (PBValInt 0), Map.fromList [(PBValLeft (PBValInt 1), 0.6), (PBValLeft (PBValInt 2), 1.0e-13)])
-- Right (0,((0.6 :+ 0.0) * 1))
-- >>> exitClause (one, Map.empty)
-- Left "Interpreter: trace: the back pattern right unit is left after elimination"
-- >>> exitClause (zero, Map.fromList [(one, 1)])
-- Left "Interpreter: trace: the back pattern right unit is left after elimination"

-- Convert a closed interpreter value back to source value syntax.
toValue :: ProgramBaseValue -> Result Value
toValue PBValUnit = return ValUnit
toValue (PBValInt n) = return (ValInt n)
toValue (PBValSuc v) = ValSuc <$> toValue v
toValue PBValEmpty = return ValEmpty
toValue (PBValCons h t) = ValCons <$> toValue h <*> toValue t
toValue (PBValVar x) = Left $ moduleName ++ "trace: unexpected variable " ++ x ++ " in a closed value"
toValue (PBValLeft v) = ValLInj <$> toValue v
toValue (PBValRight v) = ValRInj <$> toValue v
toValue (PBValPair l r) = ValPair <$> toValue l <*> toValue r

-- >>> toValue zero
-- Right left unit
-- >>> toValue (PBValPair (PBValInt 1) PBValEmpty)
-- Right <1, []>
-- >>> toValue (PBValVar "x")
-- Left "Interpreter: trace: unexpected variable x in a closed value"

-- Remove an outer left tag when one is present.
stripLeft :: ProgramBaseValue -> ProgramBaseValue
stripLeft (PBValLeft v) = v
stripLeft v = v

-- >>> stripLeft zero
-- unit
-- >>> stripLeft one
-- right unit

-- Run the elimination for a program `trace iso`; return its transcript.
elimDefsPg :: (Definitions, Program) -> Result String
elimDefsPg (defs, PgIs (IsoAnn (IsoTrace iso) _)) = do
  let env = extendIsoRecEnv (map fst defs) (map snd defs) emptyEnv
  (_, transcript) <- traceElim env iso
  return (unlines transcript)
elimDefsPg (defs, PgIs (IsoAnn (IsoVar x) _))
  | Just iso@(IsoAnn (IsoTrace _) _) <- lookup x defs = elimDefsPg (defs, PgIs iso)
elimDefsPg (_, pg) =
  Left $ moduleName ++ "elim expects a program of the form `trace ISO`, given " ++ show pg

-- >>> elimDefsPg ([], PgTm TmUnit)
-- Left "Interpreter: elim expects a program of the form `trace ISO`, given unit"
-- >>> readFile "examples/loops/clauses/cycle.iso" >>= either putStrLn putStr . (\text -> Run.check text >>= elimDefsPg)
-- clause table before elimination:
--   exit 0 -> back 0
--   exit 1 -> exit 0
--   back 0 -> exit 1
--   back 1 -> back 1
-- step 1 of 2: eliminate back 0
--   self-loop d = 0
--   factor 1/(1-d) = 1
--   remaining clause system:
--     exit 0 -> exit 1
--     exit 1 -> exit 0
--     back 1 -> back 1
-- step 2 of 2: eliminate back 1
--   self-loop d = 1
--   factor 1/(1-d): back 1 is unreachable from the other represented rows, its row is deleted
--   remaining clause system:
--     exit 0 -> exit 1
--     exit 1 -> exit 0
-- final clause iso:
--   0 <-> 1
--   1 <-> 0
-- >>> readFile "examples/loops/clauses/flip.iso" >>= either putStrLn putStr . (\text -> Run.check text >>= elimDefsPg)
-- clause table before elimination:
--   exit 0 -> 3/5 . exit 1 + 4/5 . back 1
--   exit 1 -> 3/5 . exit 0 + 4/5 . back 0
--   back 0 -> -4/5 . exit 1 + 3/5 . back 1
--   back 1 -> -4/5 . exit 0 + 3/5 . back 0
-- step 1 of 2: eliminate back 0
--   self-loop d = 0
--   factor 1/(1-d) = 1
--   remaining clause system:
--     exit 0 -> 3/5 . exit 1 + 4/5 . back 1
--     exit 1 -> 3/5 . exit 0 - 16/25 . exit 1 + 12/25 . back 1
--     back 1 -> -4/5 . exit 0 - 12/25 . exit 1 + 9/25 . back 1
-- step 2 of 2: eliminate back 1
--   self-loop d = 9/25
--   factor 1/(1-d) = 25/16
--   remaining clause system:
--     exit 0 -> -1 . exit 0
--     exit 1 -> -1 . exit 1
-- final clause iso:
--   0 <-> -1 . 0
--   1 <-> -1 . 1

-- Printing the transcript in the syntax of the source; terms below 1e-12 are not shown.
showTable :: String -> (ProgramBaseValue -> String) -> (Row -> String) -> ClauseTable -> [String]
showTable arrow showKey showR table =
  ["  " ++ pad (showKey k) ++ " " ++ arrow ++ " " ++ showR r | (k, r) <- table] where
  width = maximum (0 : [length (showKey k) | (k, _) <- table])
  -- Pad an input label to align the printed table's arrows.
  pad s = s ++ replicate (width - length s) ' '

-- >>> showTable "->" showBase (showRow showBase) []
-- []
-- >>> mapM_ putStrLn (showTable "->" showBase (showRow showBase) [(zero, Map.fromList [(zero, 0.6), (one, 0.8)]), (PBValRight (PBValInt 10), Map.empty)])
--   left unit -> 3/5 . left unit + 4/5 . right unit
--   right 10  -> 0

-- Print the significant output coefficients of one clause-table row.
showRow :: (ProgramBaseValue -> String) -> Row -> String
showRow showKey row = case terms of
  [] -> "0"
  (y, s) : rest -> term s y ++ concatMap more rest
  where
    terms = [(y, s) | (y, s) <- Map.toList row, magnitude s >= 1e-12]
    -- Print a following term with the sign of its coefficient.
    more (k, c)
      | isReal c && realPart c < 0 = " - " ++ term (negate c) k
      | otherwise = " + " ++ term c k
    -- Print one output value with its coefficient, omitting a displayed unit coefficient.
    term c k = (if isOne c then "" else showScalar c ++ " . ") ++ showKey k
    -- Test whether the imaginary component is below the display threshold.
    isReal c = abs (imagPart c) < 1e-12
    -- Test whether a coefficient is displayed as the real number one.
    isOne c = isReal c && abs (realPart c - 1) < 1e-12

-- >>> showRow showBase Map.empty
-- "0"
-- >>> showRow showBase (Map.fromList [(zero, 1)])
-- "left unit"
-- >>> showRow showBase (Map.fromList [(zero, 0.6), (one, -0.8)])
-- "3/5 . left unit - 4/5 . right unit"
-- >>> showRow showBase (Map.fromList [(zero, 0 :+ 1)])
-- "(0 :+ 1) . left unit"

-- A real scalar as a fraction p/q if q <= 1000 and p/q is within 1e-12, else as a
-- decimal; a complex scalar as (re :+ im).
showScalar :: Scale -> String
showScalar s
  | abs im < 1e-12 = showReal re
  | otherwise = "(" ++ part re ++ " :+ " ++ part im ++ ")"
  where
    re = realPart s
    im = imagPart s
    -- Parenthesize a negative real component inside a complex literal.
    part x = if x < 0 then "(" ++ showSignificant x ++ ")" else showSignificant x

-- >>> showScalar 0.6
-- "3/5"
-- >>> showScalar (-0.5)
-- "-1/2"
-- >>> showScalar 0.7071067811865476
-- "0.707107"
-- >>> showScalar (0.6 :+ (-0.8))
-- "(0.6 :+ (-0.8))"

-- Print a nearby small-denominator rational, or a decimal otherwise.
showReal :: Double -> String
showReal x = case [(p, q) | q <- [1 .. 1000 :: Integer], let p = round (x * fromIntegral q) :: Integer,
                            abs (x - fromIntegral p / fromIntegral q) < 1e-12] of
  (p, 1) : _ -> show p
  (p, q) : _ -> show p ++ "/" ++ show q
  [] -> showSignificant x

-- >>> showReal 1
-- "1"
-- >>> showReal 0.6
-- "3/5"
-- >>> showReal (1 / 3)
-- "1/3"
-- >>> showReal (sqrt 2)
-- "1.41421"

-- A double with 6 significant digits, without trailing zeros.
showSignificant :: Double -> String
showSignificant x
  | abs x < 1e-12 = "0"
  | '.' `elem` str = dropDot (dropWhileEnd (== '0') str)
  | otherwise = str
  where
    magn = floor (logBase 10 (abs x)) :: Int
    str = showFFloat (Just (max 0 (5 - magn))) x ""
    dropDot = dropWhileEnd (== '.')

-- >>> showSignificant 0
-- "0"
-- >>> showSignificant 1.0e-13
-- "0"
-- >>> showSignificant 3.14159265
-- "3.14159"
-- >>> showSignificant 1234567.89
-- "1234568"

-- A closed value, with parentheses where the source syntax needs them.
showBase :: ProgramBaseValue -> String
showBase = go False where
  -- Print one value, adding parentheses when it is used as an argument.
  go _ PBValUnit = "unit"
  go _ (PBValInt n) = show n
  go p (PBValSuc v) = paren p ("suc " ++ go True v)
  go _ PBValEmpty = "[]"
  go _ (PBValCons h t) = "(" ++ go True h ++ ":" ++ go False t ++ ")"
  go _ (PBValVar x) = x
  go p (PBValLeft v) = paren p ("left " ++ go True v)
  go p (PBValRight v) = paren p ("right " ++ go True v)
  go _ (PBValPair l r) = "<" ++ go False l ++ ", " ++ go False r ++ ">"
  paren True str = "(" ++ str ++ ")"
  paren False str = str

-- >>> showBase PBValUnit
-- "unit"
-- >>> showBase (PBValLeft one)
-- "left (right unit)"
-- >>> showBase (PBValCons (PBValInt 1) PBValEmpty)
-- "(1:[])"

-- Applying An Iso To A Term
-- Apply a clause iso linearly to the supplied superposition.
applyIso :: ProgramIsoValue -> EntangledValue -> Result EntangledValue
applyIso (PIValBase pairs env) rhs = patternMatchEnt env (map (\(v,e) -> (v, flip interpExp $ e)) pairs) rhs
applyIso iso base = Left $ moduleName ++ "Cannot apply iso " ++ show iso ++ " to " ++ show base

-- >>> applyIso (PIValBase [(PBValVar "x", ExpVal (ValLInj (ValVar "x")))] EmptyVEnv) [(1, PBValUnit)]
-- Right [(1.0 :+ 0.0,left unit)]
-- >>> applyIso (PIValLam "f" (IsoVar "f") EmptyVEnv) [(1, PBValUnit)]
-- Left "Interpreter: Cannot apply iso \\f -> f to [(1.0 :+ 0.0,unit)]"
-- >>> let flipValue = PIValBase [(zero, ExpVal (ValRInj ValUnit)), (one, ExpVal (ValLInj ValUnit))] EmptyVEnv
-- >>> applyIso flipValue [(0.6, zero), (0.8, one)]
-- Right [(0.8 :+ 0.0,left unit),(0.6 :+ 0.0,right unit)]
-- >>> applyIso reflectionValue [(0.6, zero), (0.8, one)]
-- Right [(1.0 :+ 0.0,left unit),(0.0 :+ 0.0,right unit)]

-- Applying An Iso To An Iso
-- Apply an iso lambda by binding its iso parameter in the saved environment.
applyIsoLam :: ProgramIsoValue -> ProgramIsoValue -> Result ProgramIsoValue
applyIsoLam (PIValLam var body env) rhs = interpIso (extendIsoEnv var rhs env) body
-- refusal: an iso that is not a lambda applied to an iso (the type checker lets only a lambda be applied).
applyIsoLam (PIValBase pairs env) _ =
  Left $ moduleName ++ "Expect an Iso Lambda, given an Iso Base " ++ show (PIValBase pairs env)

-- >>> applyIsoLam (PIValLam "f" (IsoVar "f") EmptyVEnv) (PIValBase [(PBValUnit, ExpVal ValUnit)] EmptyVEnv)
-- Right {unit <-> unit}
-- >>> applyIsoLam (PIValBase [(PBValUnit, ExpVal ValUnit)] EmptyVEnv) (PIValBase [] EmptyVEnv)
-- Left "Interpreter: Expect an Iso Lambda, given an Iso Base {unit <-> unit}"

-- Interpretation of Values on the Right hand side
-- Evaluate a source value using the current bindings of its variables.
interpValue :: ValEnv -> Value -> Result EntangledValue
interpValue _ ValUnit = return [(1, PBValUnit)]
interpValue _ (ValInt n) = return [(1, PBValInt n)]
interpValue env (ValSuc n) = do
  v <- interpValue env n
  mapM successor v where
    -- Increment an integer component, refusing a noninteger value.
    successor (s, PBValInt x)
      | x < maxBound = return (s, PBValInt (x + 1))
      | otherwise = Left $ moduleName ++ "Integer successor exceeds maxBound :: Int"
    -- refusal: suc of a value that is not a number (the type checker gives the argument of suc the type Int).
    successor (_, w) = Left $ moduleName ++ "suc of a value that is not a number: " ++ show w
interpValue _ ValEmpty = return [(1, PBValEmpty)]
interpValue env (ValCons v vs) = do
  v' <- interpValue env v
  vs' <- interpValue env vs
  return $ distrib2 PBValCons v' vs'
interpValue env (ValVar var) = lookupBase env var
interpValue env (ValLInj lhs) = do
  v <- interpValue env lhs
  return $ distrib1 PBValLeft v
interpValue env (ValRInj rhs) = do
  v <- interpValue env rhs
  return $ distrib1 PBValRight v
interpValue env (ValPair lhs rhs) = do
  v1 <- interpValue env lhs
  v2 <- interpValue env rhs
  return $ distrib2 PBValPair v1 v2
interpValue env (ValAnn val _) = interpValue env val

-- >>> interpValue EmptyVEnv ValUnit
-- Right [(1.0 :+ 0.0,unit)]
-- >>> interpValue (ExtendBaseVEnv "y" [(0.6, PBValUnit), (0.8, PBValInt 2)] EmptyVEnv) (ValPair (ValVar "y") (ValLInj ValUnit))
-- Right [(0.6 :+ 0.0,<unit, left unit>),(0.8 :+ 0.0,<2, left unit>)]
-- >>> interpValue EmptyVEnv (ValSuc (ValInt 2))
-- Right [(1.0 :+ 0.0,3)]
-- >>> interpValue EmptyVEnv (ValSuc ValUnit)
-- Left "Interpreter: suc of a value that is not a number: unit"


-- Interpretation of Patterns in LHS
-- Read source input patterns as interpreter patterns, retaining their variables.
interpPats :: ValEnv -> [Value] -> Result [ProgramBaseValue]
interpPats _ [] = return []
interpPats env (v:vs) = do
  v' <- interpPat env v
  vs' <- interpPats env vs
  return (v' : vs')

-- >>> interpPats EmptyVEnv []
-- Right []
-- >>> interpPats EmptyVEnv [ValLInj (ValVar "x"), ValAnn (ValRInj ValUnit) qubit]
-- Right [left x,right unit]

-- Interpretation of One Pattern in LHS
-- Read one source input pattern as an interpreter pattern.
interpPat :: ValEnv -> Value -> Result ProgramBaseValue
interpPat _ ValUnit = return PBValUnit
interpPat _ (ValInt n) = return $ PBValInt n
interpPat env (ValSuc n) = do
  v <- interpPat env n
  return $ PBValSuc v
interpPat _ ValEmpty = return $ PBValEmpty
interpPat env (ValCons v vs) = do
  v' <- interpPat env v
  vs' <- interpPat env vs
  return $ PBValCons v' vs'
interpPat _ (ValVar var) = return $ PBValVar var
interpPat env (ValLInj lhs) = do
  rst <- interpPat env lhs
  return $ PBValLeft rst
interpPat env (ValRInj rhs) = do
  rst <- interpPat env rhs
  return $ PBValRight rst
interpPat env (ValPair lhs rhs) = do
  v1 <- interpPat env lhs
  v2 <- interpPat env rhs
  return $ PBValPair v1 v2
interpPat env (ValAnn val _) = interpPat env val

-- >>> interpPat EmptyVEnv ValUnit
-- Right unit
-- >>> interpPat EmptyVEnv (ValPair (ValVar "x") (ValSuc (ValInt 0)))
-- Right <x, suc 0>


-- Interpretation of Expressions
-- Evaluate a clause expression, combining amplitudes through local iso calls.
interpExp :: ValEnv -> Exp -> Result EntangledValue
interpExp env (ExpVal v) = interpValue env v
interpExp env (ExpLet pat iso pat' body) = do
  rhsIso <- interpIso env iso
  rhsVal <- interpRhsPat env pat'
  vRhs <- applyIso rhsIso rhsVal
  patternValue <- patToVal pat
  patternMatchEnt env [(patternValue, (flip interpExp $ body))] vRhs
interpExp env (ExpScale s e) = do
  es <- interpExp env e
  return $ sortBy (\(_,a) (_,b) -> compare a b) $ scaleEnt s es
interpExp _ (ExpPlus []) = return []
interpExp env (ExpPlus (e:es)) = do
  v <- interpExp env e
  vs <- interpExp env (ExpPlus es)
  return $ mergeEnt v vs

-- >>> interpExp EmptyVEnv (ExpVal ValUnit)
-- Right [(1.0 :+ 0.0,unit)]
-- >>> interpExp EmptyVEnv (ExpPlus [])
-- Right []
-- >>> interpExp EmptyVEnv (ExpPlus [ExpScale 0.6 (ExpVal (ValRInj ValUnit)), ExpScale 0.8 (ExpVal (ValLInj ValUnit))])
-- Right [(0.8 :+ 0.0,left unit),(0.6 :+ 0.0,right unit)]
-- >>> let superposeY = ExpPlus [ExpScale 0.6 (ExpVal (ValLInj (ValVar "y"))), ExpScale 0.8 (ExpVal (ValRInj (ValVar "y")))]
-- >>> interpExp (ExtendBaseVEnv "x" [(1, zero)] (ExtendIsoVEnv "X" flipValue EmptyVEnv)) (ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") superposeY)
-- Right [(0.6 :+ 0.0,left right unit),(0.8 :+ 0.0,right right unit)]

-- Interpretation of Patterns in iso RHS' RHS
-- Assemble a local iso argument from its bound variables and product structure.
interpRhsPat :: ValEnv -> Pattern -> Result EntangledValue
interpRhsPat _ PtUnit = return [(1, PBValUnit)]
interpRhsPat env (PtPair p q) = distrib2 PBValPair <$> interpRhsPat env p <*> interpRhsPat env q
interpRhsPat env (PtSingleVar var) = lookupBase env var
interpRhsPat env (PtMultiVar (var : [])) = lookupBase env var
interpRhsPat env (PtMultiVar (var : vars)) = do
  val <- lookupBase env var
  vals <- interpRhsPat env (PtMultiVar vars)
  return $ distrib2 PBValPair val vals
interpRhsPat _ pat = Left $ moduleName ++ "Invalid pattern: " ++ show pat

-- >>> interpRhsPat (ExtendBaseVEnv "x" [(1, PBValUnit)] EmptyVEnv) (PtSingleVar "x")
-- Right [(1.0 :+ 0.0,unit)]
-- >>> interpRhsPat (ExtendBaseVEnv "a" [(1, PBValInt 1)] (ExtendBaseVEnv "b" [(1, PBValInt 2)] EmptyVEnv)) (PtMultiVar ["a", "b"])
-- Right [(1.0 :+ 0.0,<1, 2>)]
-- >>> interpRhsPat EmptyVEnv (PtMultiVar [])
-- Left "Interpreter: Invalid pattern: <>"

-- Given a pattern value and an entangled value, try to evaluate it.
-- Match the supplied components and add their weighted outputs; the empty sum stays zero.
patternMatchEnt :: ValEnv -> [(ProgramBaseValue , (ValEnv -> Result EntangledValue))] -> EntangledValue -> Result EntangledValue
patternMatchEnt env pairs [(s,v)] = do
  vs <- patternMatch env pairs v
  return $ scaleEnt s vs
patternMatchEnt env pairs ((s,v):vs) = do
  rst <- patternMatch env pairs v
  rst' <- patternMatchEnt env pairs vs
  let scaledRst = scaleEnt s rst
  return $ mergeEnt scaledRst rst'
patternMatchEnt _ _ [] = return []

-- >>> patternMatchEnt EmptyVEnv [] []
-- Right []
-- >>> patternMatchEnt EmptyVEnv [(PBValVar "x", \env -> lookupBase env "x")] [(0.6, PBValUnit), (0.8, PBValInt 1)]
-- Right [(0.6 :+ 0.0,unit),(0.8 :+ 0.0,1)]

-- Pattern Matching in iso RHS
-- Use the runtime matcher to decide whether one ground input belongs to a pattern.
matchesPattern :: Value -> ProgramBaseValue -> Result Bool
matchesPattern source input = do
  patternValue <- interpPat EmptyVEnv source
  return (case unify [] patternValue input of Just _ -> True; Nothing -> False)

-- >>> matchesPattern (ValVar "x") PBValUnit
-- Right True

-- Use the first matching input pattern to evaluate its output expression.
patternMatch :: ValEnv -> [(ProgramBaseValue , (ValEnv -> Result EntangledValue))] -> ProgramBaseValue -> Result EntangledValue
patternMatch _ [] val = Left $ moduleName ++ "Invalid pattern: no match for the value " ++ show val
patternMatch env ((lhs , rhs) : tl) v =
  case unify [] lhs v of
    Just pairs -> let env' = foldr (\(var, val) acc ->
                                      extendBaseEnv var [(1, val)] acc)
                             env pairs
                  in rhs env'
    Nothing -> patternMatch env tl v

-- >>> patternMatch EmptyVEnv [(PBValLeft (PBValVar "x"), \env -> lookupBase env "x")] (PBValLeft (PBValInt 3))
-- Right [(1.0 :+ 0.0,3)]
-- >>> patternMatch EmptyVEnv [(PBValLeft (PBValVar "x"), \env -> lookupBase env "x")] (PBValRight (PBValInt 3))
-- Left "Interpreter: Invalid pattern: no match for the value right 3"

-- | Pattern variables with the closed values they are bound to.
type Bindings = [(String, ProgramBaseValue)]

-- | The bindings under which a pattern (a closed value that may hold variables) matches a closed
-- value of the same type, added to the given ones; Nothing when it does not match.
unify :: Bindings -> ProgramBaseValue -> ProgramBaseValue -> Maybe Bindings
unify env v1 v2 | v1 == v2 = Just env
unify env (PBValVar var) v = Just $ (var , v) : env
unify env (PBValCons v1 vs1) (PBValCons v2 vs2) = do
  env' <- unify env v1 v2
  unify env' vs1 vs2
unify env (PBValSuc v1) (PBValSuc v2) = unify env v1 v2
unify _ (PBValSuc _) (PBValInt 0) = Nothing
unify env (PBValSuc v1) (PBValInt n) = unify env v1 (PBValInt (n-1))
unify env (PBValInt n) (PBValSuc v1) = unify env (PBValSuc v1) (PBValInt n)
unify env (PBValLeft v1) (PBValLeft v2) = unify env v1 v2
unify env (PBValRight v1) (PBValRight v2) = unify env v1 v2
unify env (PBValPair l1 r1) (PBValPair l2 r2) = do
  env' <- unify env l1 l2
  unify env' r1 r2
unify env v1 (PBValVar var) = unify env (PBValVar var) v1
unify _ _ _ = Nothing

-- >>> unify [] PBValUnit PBValUnit
-- Just []
-- >>> unify [] (PBValVar "x") (PBValInt 3)
-- Just [("x",3)]
-- >>> unify [] (PBValPair (PBValVar "x") (PBValLeft (PBValVar "y"))) (PBValPair PBValUnit (PBValLeft (PBValInt 2)))
-- Just [("y",2),("x",unit)]
-- >>> unify [] (PBValLeft (PBValVar "x")) one
-- Nothing
-- >>> unify [] (PBValSuc (PBValVar "n")) (PBValInt 3)
-- Just [("n",2)]
-- >>> unify [] (PBValSuc (PBValVar "n")) (PBValInt 0)
-- Nothing

-- Extending Environments With Patterns For A List of Values
-- Read a local binding pattern as an interpreter pattern of the same product shape.
patToVal :: Pattern -> Result ProgramBaseValue
patToVal PtUnit = return PBValUnit
patToVal (PtPair p q) = PBValPair <$> patToVal p <*> patToVal q
patToVal (PtSingleVar var) = return (PBValVar var)
patToVal (PtMultiVar [var]) = return (PBValVar var)
patToVal (PtMultiVar (var:vars)) = PBValPair (PBValVar var) <$> patToVal (PtMultiVar vars)
patToVal (PtMultiVar []) = Left $ moduleName ++ "An empty variable tuple is not a product pattern"

-- >>> patToVal (PtSingleVar "x")
-- Right x
-- >>> patToVal (PtMultiVar ["x", "y", "z"])
-- Right <x, <y, z>>

-- Environment Lookup
-- The empty environment of value and iso bindings.
emptyEnv :: ValEnv
emptyEnv = EmptyVEnv

-- >>> emptyEnv
-- EmptyVEnv

-- Bind a value variable to its weighted sum of closed values.
extendBaseEnv :: String -> EntangledValue -> ValEnv -> ValEnv
extendBaseEnv var val env = ExtendBaseVEnv var val env

-- >>> extendBaseEnv "x" [(1, PBValUnit)] emptyEnv
-- ExtendBaseVEnv "x" [(1.0 :+ 0.0,unit)] EmptyVEnv

-- Bind an iso name to an already evaluated iso.
extendIsoEnv :: String -> ProgramIsoValue -> ValEnv -> ValEnv
extendIsoEnv var val env = ExtendIsoVEnv var val env

-- >>> extendIsoEnv "X" (PIValBase [(PBValUnit, ExpVal ValUnit)] EmptyVEnv) emptyEnv
-- ExtendIsoVEnv "X" {unit <-> unit} EmptyVEnv

-- Keep named source definitions together with their shared recursive scope.
extendIsoRecEnv :: [String] -> [Iso] -> ValEnv -> ValEnv
extendIsoRecEnv vars bodies env = ExtendIsoRecEnv vars bodies env

-- >>> extendIsoRecEnv ["X"] [IsoVar "X"] emptyEnv
-- ExtendIsoRecEnv ["X"] [X] EmptyVEnv

-- Choose an internal name longer than the names recorded in the environment.
uniqueName :: ValEnv -> String
uniqueName env = "id_" ++ replicate (envLength env + 1) '_' where
  -- Bound the lengths of names already present when choosing an internal name.
  envLength :: ValEnv -> Int
  envLength EmptyVEnv = 0
  envLength (ExtendIsoVEnv var _ env') = max (length var) (envLength env')
  envLength (ExtendBaseVEnv var _ env') = max (length var) (envLength env')
  envLength (ExtendIsoRecEnv vars _ env') = max (length $ foldr (++) "" vars) (envLength env')

-- >>> uniqueName EmptyVEnv
-- "id__"
-- >>> uniqueName (ExtendIsoRecEnv ["flip", "X"] [] EmptyVEnv)
-- "id_______"

-- Prefix a name with an underscore for the next generated parameter.
newName :: String -> String
newName var = "_" ++ var

-- >>> newName "id_0"
-- "_id_0"

-- Return a value binding from the nearest scope, or report an unbound name.
lookupBase :: ValEnv -> String -> Result EntangledValue
lookupBase EmptyVEnv var = Left $ moduleName ++ "Cannot find the value " ++ var
lookupBase (ExtendIsoVEnv _ _ env) var = lookupBase env var
lookupBase (ExtendIsoRecEnv _ _ env) var = lookupBase env var
lookupBase (ExtendBaseVEnv var val env) var'
  | var == var' = return val
  | otherwise = lookupBase env var'

-- >>> lookupBase (ExtendBaseVEnv "x" [(1, PBValUnit)] EmptyVEnv) "x"
-- Right [(1.0 :+ 0.0,unit)]
-- >>> lookupBase EmptyVEnv "x"
-- Left "Interpreter: Cannot find the value x"
-- >>> lookupBase (ExtendIsoRecEnv ["x"] [IsoVar "x"] EmptyVEnv) "x"
-- Left "Interpreter: Cannot find the value x"

-- Find an iso binding, evaluating a recursive definition in its shared scope.
lookupIso :: ValEnv -> String -> Result ProgramIsoValue
lookupIso EmptyVEnv var = Left $ moduleName ++ "Cannot find the iso " ++ var
lookupIso (ExtendIsoVEnv var iso env) var'
  | var == var' = return iso
  | otherwise = lookupIso env var'
lookupIso (ExtendIsoRecEnv vars bodies env) var' =
  case lookup var' (zip vars bodies) of
    Just body -> interpIso (ExtendIsoRecEnv vars bodies env) body
    Nothing -> lookupIso env var'
lookupIso (ExtendBaseVEnv _ _ env) var = lookupIso env var

-- >>> lookupIso EmptyVEnv "X"
-- Left "Interpreter: Cannot find the iso X"
-- >>> lookupIso (ExtendIsoRecEnv ["X"] [IsoValue [(ValUnit, ExpVal ValUnit)]] EmptyVEnv) "X"
-- Right {unit <-> unit}
-- >>> lookupIso (ExtendBaseVEnv "X" [] EmptyVEnv) "X"
-- Left "Interpreter: Cannot find the iso X"
