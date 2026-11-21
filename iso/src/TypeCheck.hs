-- | Infer types or check them against an expected type. The annotations
-- left on clauses are used during evaluation.

module TypeCheck (typeInfer, typeInferDefsPg) where

import Control.Monad (foldM)
import qualified Legacy.Recursion as Recursion
import Syntax

-- The prefix attached to type-checking refusals.
moduleName :: String
moduleName = "Type Check: "

-- >>> moduleName
-- "Type Check: "

-- Type infer declarations
-- Collect declared iso types, check their bodies and annotate the final program.
typeInferDefsPg :: (Definitions, Program) -> Result (Definitions, Program)
typeInferDefsPg (defs, pgm) = do
  env <- collectTypes defs
  defs' <- checkDefs env defs
  pgm' <- typeInferEnv env pgm
  return (defs', pgm')

-- >>> typeInferDefsPg ([], PgTm TmUnit)
-- Right ([],unit)
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> let qubitToQubit = ITyBase qubit qubit
-- >>> let flipLiterals = [(ValInt 0, ExpVal (ValInt 1)), (ValInt 1, ExpVal (ValInt 0))]
-- >>> typeInferDefsPg ([("X", IsoAnn (IsoValue flipLiterals) qubitToQubit)], PgTm (TmIsoApp (IsoVar "X") (TmInt 0)))
-- Right ([("X",{left unit <-> right unit; right unit <-> left unit})],(X left unit))
-- >>> readFile "examples/loops/clauses/undo.iso" >>= print . fmap (\(_, PgIs (IsoAnn _ ty)) -> ty) . (\text -> FlatParser.parseDefsPg text >>= Reduce.foldDefsPg >>= typeInferDefsPg)
-- Right (Unit + Unit) <-> (Unit + Unit)

-- Remove value-variable bindings, retaining iso types in the environment.
removeBaseVar :: TypEnv -> TypEnv
removeBaseVar = filter f where
  f (_, Left _) = False
  f (_, Right _) = True

-- >>> removeBaseVar []
-- []
-- >>> let unitToUnit = ITyBase BTyUnit BTyUnit
-- >>> removeBaseVar [("x", Left BTyUnit), ("X", Right unitToUnit)]
-- [("X",Right Unit <-> Unit)]

-- Collect declared iso types, inferring abbreviated loop types when needed.
collectTypes :: Definitions -> Result TypEnv
collectTypes [] = return emptyTypEnv
collectTypes ((var, IsoAnn _ ty):ds) = do
  env <- collectTypes ds
  return $ extIsoEnv env var ty
-- A definition `var = loop { clauses }` needs no declaration: the type is read off the clauses.
collectTypes ((var, IsoTrace (IsoValue pairs)):ds) = do
  env <- collectTypes ds
  ty <- loopBodyType pairs >>= traceType
  return $ extIsoEnv env var ty
collectTypes ((var, d):_) = Left $ "Invalid definition: " ++ var ++ " = " ++ show d

-- >>> collectTypes []
-- Right []
-- >>> collectTypes [("X", IsoAnn (IsoVar "Y") unitToUnit)]
-- Right [("X",Right Unit <-> Unit)]
-- >>> collectTypes [("X", IsoVar "Y")]
-- Left "Invalid definition: X = Y"
-- >>> let exit0 = ValLInj (ValInt 0)
-- >>> let back0 = ValRInj (ValInt 0)
-- >>> let exit1 = ValLInj (ValInt 1)
-- >>> let back1 = ValRInj (ValInt 1)
-- >>> let cycleClauses = [(exit0, ExpVal back0), (back0, ExpVal exit1), (exit1, ExpVal exit0), (back1, ExpVal back1)]
-- >>> collectTypes [("cycle", IsoTrace (IsoValue cycleClauses))]
-- Right [("cycle",Right (Unit + Unit) <-> (Unit + Unit))]

-- Check each definition against its declared type in the supplied environment.
checkDefs :: TypEnv -> Definitions -> Result Definitions
checkDefs _ [] = return []
checkDefs env ((var,IsoAnn d ty):ds) = do
  defs <- checkDefs env ds
  (ty', d') <- tcIso env d ty
  return $ (var,IsoAnn d' ty'):defs
checkDefs env ((var,iso@(IsoTrace (IsoValue _))):ds) = do
  defs <- checkDefs env ds
  (_, iso') <- tiIso env iso
  return $ (var,iso'):defs
checkDefs _ ((var,_):_) = Left $ moduleName ++ var ++ " doesn't have a type declaration!"

-- >>> checkDefs [] []
-- Right []
-- >>> checkDefs [("X", Right unitToUnit)] [("X", IsoAnn (IsoValue [(ValUnit, ExpVal ValUnit)]) unitToUnit)]
-- Right [("X",{unit <-> unit})]
-- >>> checkDefs [] [("X", IsoAnn (IsoValue [(ValUnit, ExpVal (ValInt 3))]) unitToUnit)]
-- Left "Type Check: Expect Unit, got Int in 3"
-- >>> checkDefs [] [("X", IsoVar "Y")]
-- Left "Type Check: X doesn't have a type declaration!"

-- Type infer program
-- Infer and annotate a program with no names initially in scope.
typeInfer :: Program -> Result Program
typeInfer = typeInferEnv emptyTypEnv

-- >>> typeInfer (PgTm TmUnit)
-- Right unit
-- >>> typeInfer (PgTm (TmLInj TmUnit))
-- Left "Type Check: Type annotation is required for the term left unit"
-- >>> typeInfer (PgTm (TmAnn (TmLInj TmUnit) qubit))
-- Right left unit
-- >>> typeInfer (PgIs (IsoTrace (IsoValue cycleClauses)))
-- Right trace {left left unit <-> right left unit; right left unit <-> left right unit; left right unit <-> left left unit; right right unit <-> right right unit}

-- Infer and annotate the final term or source iso in the given environment.
typeInferEnv :: TypEnv -> Program -> Result Program
typeInferEnv env (PgTm tm) = do
  rst <- tiTm env tm
  return $ PgTm $ snd rst
typeInferEnv env (PgIs iso) = do
  rst <- tiIso env iso
  return $ PgIs $ snd rst

-- >>> typeInferEnv [("x", Left BTyUnit)] (PgTm (TmVar "x"))
-- Right x
-- >>> typeInferEnv [] (PgTm (TmVar "x"))
-- Left "Type Check: Cannot find the base type variable \"x\""
-- >>> typeInferEnv [("X", Right unitToUnit)] (PgIs (IsoVar "X"))
-- Right X

-- Bidirectional type checking for Terms
-- Return a type annotated term together with its type.
tiTm :: TypEnv -> Term -> Result (BaseType, Term)
tiTm _ TmUnit = return (BTyUnit , TmAnn TmUnit BTyUnit)
tiTm _ (TmInt n) = return (BTyInt , TmAnn (TmInt n) BTyInt)
tiTm env (TmSuc tm) = do
  (_, tm') <- tcTm env tm BTyInt
  return (BTyInt, TmAnn (TmSuc tm') BTyInt)
tiTm _ TmEmpty = Left $ moduleName ++ "Type annotation is required for empty list!"
tiTm env (TmCons v vs) = do
  (ty, v') <- tiTm env v
  (_, vs') <- tcTm env vs (BTyList ty)
  return (BTyList ty, TmAnn (TmCons v' vs') (BTyList ty))
tiTm env (TmVar var) = do
  ty <- lookupBaseType env var
  return (ty , TmAnn (TmVar var) ty)
tiTm _ (TmLInj tm) = Left $ moduleName ++ "Type annotation is required for the term " ++ show (TmLInj tm)
tiTm _ (TmRInj tm) = Left $ moduleName ++ "Type annotation is required for the term " ++ show (TmRInj tm)
tiTm env (TmPair l r) = do
  (lTy, lTm) <- tiTm env l
  (rTy, rTm) <- tiTm env r
  let oType = BTyProd lTy rTy
  return (oType , TmAnn (TmPair lTm rTm) oType)
tiTm env (TmIsoApp iso tm) = do
  (isoTy, iso') <- tiIso env iso
  (randTy, bodyTy) <- tcRator iso' isoTy
  (_, tm') <- tcTm env tm randTy
  return (bodyTy , TmAnn (TmIsoApp iso' tm') bodyTy)
tiTm env (TmLet pat rhs body) = do
  -- remove all preceding base variables from the environment
  (rhsTy, rhs') <- tiTm (removeBaseVar env) rhs
  newEnv <- extPatEnv env pat rhsTy
  (bodyTy, body') <- tiTm newEnv body
  return (bodyTy , TmAnn (TmLet pat rhs' body') bodyTy)
tiTm env (TmScale s tm) = do
  (ty, tm') <- tiTm env tm
  return (ty, TmAnn (TmScale s tm') ty)
tiTm _ (TmPlus []) = Left $ moduleName ++ "The zero term needs a type annotation"
tiTm env (TmPlus (tm:tms)) = do
  (ty, tm') <- tiTm env tm
  rest <- mapM (fmap snd . flip (tcTm env) ty) tms
  return (ty, TmAnn (TmPlus (tm':rest)) ty)
tiTm env (TmAnn tm ty) = tcTm env tm ty

-- >>> tiTm [] TmUnit
-- Right (Unit,unit)
-- >>> tiTm [] TmEmpty
-- Left "Type Check: Type annotation is required for empty list!"
-- >>> tiTm [] (TmRInj TmUnit)
-- Left "Type Check: Type annotation is required for the term right unit"
-- >>> tiTm [] (TmPair TmUnit (TmInt 2))
-- Right ((Unit x Int),<unit, 2>)
-- >>> tiTm [] (TmCons (TmInt 1) TmEmpty)
-- Right ([Int],1:[])
-- >>> tiTm [("X", Right qubitToQubit)] (TmIsoApp (IsoVar "X") (TmInt 1))
-- Right ((Unit + Unit),(X right unit))
-- >>> tiTm [] (TmLet (PtMultiVar ["x", "y"]) (TmPair TmUnit (TmInt 2)) (TmVar "y"))
-- Right (Int,let <x, y> = <unit, 2> in y)

-- Check a term against the expected base type and annotate its components.
tcTm :: TypEnv -> Term -> BaseType -> Result (BaseType, Term)
tcTm env TmUnit ty =
  if typeEqual env BTyUnit ty
  then return (BTyUnit , TmAnn TmUnit BTyUnit)
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyUnit ++ " in " ++ show TmUnit
tcTm env (TmInt n) ty | isQubitLit n ty = tcTm env (if n == 0 then TmLInj TmUnit else TmRInj TmUnit) ty
tcTm env (TmInt n) ty =
  if typeEqual env BTyInt ty
  then return (BTyInt , TmAnn (TmInt n) BTyInt)
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyInt ++ " in " ++ show (TmInt n)
tcTm _ TmEmpty (BTyList ty) = return (BTyList ty, TmAnn TmEmpty (BTyList ty))
tcTm env (TmSuc tm) BTyInt = do
  (_, tm') <- tcTm env tm BTyInt
  return (BTyInt, TmAnn (TmSuc tm') BTyInt)
tcTm env (TmCons v vs) (BTyList ty) = do
  (_, v') <- tcTm env v ty
  (_, vs') <- tcTm env vs (BTyList ty)
  return (BTyList ty, TmAnn (TmCons v' vs') (BTyList ty))
tcTm env (TmVar var) ty = do
  ty' <- lookupBaseType env var
  if typeEqual env ty' ty
    then return (ty, TmAnn (TmVar var) ty)
    else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show ty' ++ " in " ++ show (TmVar var)
tcTm env (TmLInj tm) (BTySum lTy rTy) = do
  (_, tm') <- tcTm env tm lTy
  let rstTy = BTySum lTy rTy
  return (rstTy , TmAnn (TmLInj tm') rstTy)
tcTm env (TmRInj tm) (BTySum lTy rTy) = do
  (_, tm') <- tcTm env tm rTy
  let rstTy = BTySum lTy rTy
  return (rstTy , TmAnn (TmRInj tm') rstTy)
tcTm env (TmPair lhs rhs) (BTyProd lTy rTy) = do
  (_, lhs') <- tcTm env lhs lTy
  (_, rhs') <- tcTm env rhs rTy
  let oType = BTyProd lTy rTy
  return (oType , TmAnn (TmPair lhs' rhs') oType)
tcTm env (TmIsoApp iso tm) ty = do
  (isoTy, iso') <- tiIso env iso
  (randTy, bodyTy) <- tcRator iso' isoTy
  (_, tm') <- tcTm env tm randTy
  if typeEqual env bodyTy ty
    then return (bodyTy , TmAnn (TmIsoApp iso' tm') bodyTy)
    else Left $ moduleName ++ "The application returns " ++ show bodyTy ++ ", expected " ++ show ty
tcTm env (TmLet pat rhs body) ty = do
  -- remove all preceding base variables from the environment
  (rhsTy, rhs') <- tiTm (removeBaseVar env) rhs
  newEnv <- extPatEnv env pat rhsTy
  (_, body') <- tcTm newEnv body ty
  return (ty , TmAnn (TmLet pat rhs' body') ty)
tcTm env (TmScale s tm) ty = do
  (_, tm') <- tcTm env tm ty
  return (ty, TmAnn (TmScale s tm') ty)
tcTm env (TmPlus tms) ty = do
  parts <- mapM (fmap snd . flip (tcTm env) ty) tms
  return (ty, TmAnn (TmPlus parts) ty)
tcTm env (TmAnn tm ty) ty' =
  if typeEqual env ty ty'
  then tcTm env tm ty'
  else Left $ moduleName ++ "Expect " ++ show tm ++ " to have type " ++ show ty ++ ", conflict with " ++ show ty'
tcTm _ tm ty = Left $ moduleName ++ "Expect " ++ show tm ++ " to have type " ++ show ty

-- >>> tcTm [] TmUnit BTyUnit
-- Right (Unit,unit)
-- >>> tcTm [] TmUnit BTyInt
-- Left "Type Check: Expect Int, got Unit in unit"
-- >>> tcTm [] (TmInt 0) qubit
-- Right ((Unit + Unit),left unit)
-- >>> tcTm [] (TmInt 2) qubit
-- Left "Type Check: Expect (Unit + Unit), got Int in 2"
-- >>> tcTm [] (TmRInj (TmInt 7)) (BTySum BTyUnit BTyInt)
-- Right ((Unit + Int),right 7)
-- >>> tcTm [] TmEmpty (BTyList BTyInt)
-- Right ([Int],[])

-- Bidirectional type checking for Isos
-- Infer a source iso's boundary types and annotate its subprograms.
tiIso :: TypEnv -> Iso -> Result (IsoType, Iso)
tiIso env (IsoValue pairs) = do
  (otype,pairs') <- tiIsoPairs env pairs
  let ov = IsoAnn (IsoValue pairs') otype
  return (otype , ov)
tiIso env (IsoVar var) = do
  otype <- lookupIsoType env var
  let ov = IsoAnn (IsoVar var) otype
  return (otype , ov)
tiIso env (IsoLam var vLhsTy vRhsTy body) = do
  let newEnv = extIsoEnv env var (ITyBase vLhsTy vRhsTy)
  (bodyTy, body') <- tiIso newEnv body
  let otype = ITyFun vLhsTy vRhsTy bodyTy
  let ov = IsoAnn (IsoLam var vLhsTy vRhsTy body') otype
  return (otype , ov)
tiIso env (IsoApp rator rand) = do
  (ratorTy, rator') <- tiIso env rator
  (randTy, rand') <- tiIso env rand
  case (ratorTy , randTy) of
    (ITyFun lhsTy rhsTy bodyTy, ITyBase randLhsTy randRhsTy) ->
      if typeEqual env lhsTy randLhsTy && typeEqual env rhsTy randRhsTy
      then return (bodyTy , IsoAnn (IsoApp rator' rand') bodyTy)
      else Left $ moduleName ++ "Expect " ++ show rator ++ " and " ++ show rand  ++ " to have matched type!"
    (_, _) -> Left $ moduleName ++ "Expect " ++ show rator ++ " to have the type (Iso -> Iso)!"
tiIso env (IsoFix var lhs rhs body) = do
  let newEnv = extIsoEnv env var (ITyBase lhs rhs)
  (bodyTy, body') <- tiIso newEnv body
  Recursion.checkFix var lhs rhs bodyTy body'
  let ov = IsoAnn (IsoFix var lhs rhs body') bodyTy
  return (bodyTy , ov)
tiIso env (IsoTrace iso) = do
  (isoTy, iso') <- tiTraceBody env iso
  ty <- traceType isoTy
  return (ty , IsoAnn (IsoTrace iso') ty)
tiIso env (IsoAnn iso ty) = tcIso env iso ty
tiIso env (IsoSeq f g) = do
  (tf, f') <- tiIso env f
  (tg, g') <- tiIso env g
  (a, b) <- tcRator f tf
  (b', c) <- tcRator g tg
  if typeEqual env b b'
    then let ty = ITyBase a c in return (ty, IsoAnn (IsoSeq f' g') ty)
    else Left $ moduleName ++ "Sequence has different intermediate types: " ++ show b ++ ", " ++ show b'
tiIso env (IsoSum f g) = tiIsoBinary env BTySum IsoSum f g
tiIso env (IsoTensor f g) = tiIsoBinary env BTyProd IsoTensor f g
tiIso env (IsoDagger f) = do
  (tf, f') <- tiIso env f
  (a, b) <- tcRator f tf
  let ty = ITyBase b a
  return (ty, IsoAnn (IsoDagger f') ty)

-- Infer the independent inputs and outputs of sum or tensor.
tiIsoBinary :: TypEnv -> (BaseType -> BaseType -> BaseType) -> (Iso -> Iso -> Iso) -> Iso -> Iso -> Result (IsoType, Iso)
tiIsoBinary env pair construct f g = do
  (tf, f') <- tiIso env f
  (tg, g') <- tiIso env g
  (a, b) <- tcRator f tf
  (c, d) <- tcRator g tg
  let ty = ITyBase (pair a c) (pair b d)
  return (ty, IsoAnn (construct f' g') ty)

-- >>> tiIso [] (IsoValue [(ValUnit, ExpVal ValUnit)])
-- Right (Unit <-> Unit,{unit <-> unit})
-- >>> tiIso [] (IsoVar "X")
-- Left "Type Check: Cannot find the iso variable \"X\""
-- >>> tiIso [] (IsoValue [(ValLInj ValUnit, ExpVal ValUnit)])
-- Left "Type Check: Type annotation is required for a Left value unit!"
-- >>> tiIso [] (IsoLam "f" BTyUnit BTyUnit (IsoVar "f"))
-- Right ((Unit <-> Unit) -> Unit <-> Unit,\f :: (Unit <-> Unit) ->f)
-- >>> tiIso [] (IsoTrace (IsoValue cycleClauses))
-- Right ((Unit + Unit) <-> (Unit + Unit),trace {left left unit <-> right left unit; right left unit <-> left right unit; left right unit <-> left left unit; right right unit <-> right right unit})

-- Check a source iso against its expected type and annotate its subprograms.
tcIso :: TypEnv -> Iso -> IsoType -> Result (IsoType, Iso)
tcIso env (IsoValue pairs) (ITyBase lhsTy rhsTy) = do
  (otype,pairs') <- tcIsoPairs env pairs lhsTy rhsTy
  let ov = IsoAnn (IsoValue pairs') otype
  return (otype , ov)
tcIso env (IsoVar var) ty = do
  ty' <- lookupIsoType env var
  if isoTypeEqual env ty' ty
    then return (ty, IsoAnn (IsoVar var) ty)
    else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show ty' ++ " in " ++ show (IsoVar var)
tcIso env node@(IsoLam {}) ty = tcIsoLambda env node ty
tcIso env (IsoApp rator rand) ty = do
  (ratorTy, rator') <- tiIso env rator
  case ratorTy of
    ITyFun lhsTy rhsTy bodyTy
      | isoTypeEqual env bodyTy ty ->
        do
          (_, rand') <- tcIso env rand (ITyBase lhsTy rhsTy)
          return (ty, IsoAnn (IsoApp rator' rand') ty)
    _ -> Left $ moduleName ++ "Expect " ++ show rator ++ " to have the type (Iso -> Iso)!"
tcIso env (IsoFix var lhs rhs body) ty = do
  let newEnv = extIsoEnv env var (ITyBase lhs rhs)
  (bodyTy, body') <- tcIso newEnv body ty
  Recursion.checkFix var lhs rhs bodyTy body'
  let ov = IsoAnn (IsoFix var lhs rhs body') bodyTy
  return (bodyTy , ov)
-- The loop-back summand c cannot be read off the expected type a <-> b, so the
-- body is inferred and its type compared with the expected one.
tcIso env (IsoTrace iso) ty = do
  (isoTy, iso') <- tiTraceBody env iso
  ty' <- traceType isoTy
  if isoTypeEqual env ty' ty
    then return (ty, IsoAnn (IsoTrace iso') ty)
    else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show ty' ++ " in " ++ show (IsoTrace iso)
tcIso env (IsoAnn iso ty) ty' | isoTypeEqual env ty ty' = tcIso env iso ty'
tcIso env (IsoSum f g) (ITyBase (BTySum a c) (BTySum b d)) = do
  (_, f') <- tcIso env f (ITyBase a b)
  (_, g') <- tcIso env g (ITyBase c d)
  let ty = ITyBase (BTySum a c) (BTySum b d)
  return (ty, IsoAnn (IsoSum f' g') ty)
tcIso env (IsoTensor f g) (ITyBase (BTyProd a c) (BTyProd b d)) = do
  (_, f') <- tcIso env f (ITyBase a b)
  (_, g') <- tcIso env g (ITyBase c d)
  let ty = ITyBase (BTyProd a c) (BTyProd b d)
  return (ty, IsoAnn (IsoTensor f' g') ty)
tcIso env (IsoDagger f) (ITyBase a b) = do
  (_, f') <- tcIso env f (ITyBase b a)
  return (ITyBase a b, IsoAnn (IsoDagger f') (ITyBase a b))
tcIso env iso@(IsoSeq _ _) ty = do
  (inferred, checked) <- tiIso env iso
  if isoTypeEqual env inferred ty then return (ty, checked)
    else Left $ moduleName ++ "Sequence has type " ++ show inferred ++ ", expected " ++ show ty
tcIso _ (IsoAnn iso ty) ty' =
  Left $ moduleName ++ "IsoAnn " ++ show iso ++ " has two different type declarations: " ++
  show ty ++ ", " ++ show ty'
tcIso _ iso ty =
  Left $ moduleName ++ "IsoAnn " ++ show iso ++ " has incorrect type: " ++ show ty

-- Check a parameterized iso in the inherited higher-order extension.
tcIsoLambda :: TypEnv -> Iso -> IsoType -> Result (IsoType, Iso)
tcIsoLambda env (IsoLam var vLhsTy vRhsTy body) ty =
  case ty of
    ITyFun vLhsTy' vRhsTy' bodyTy
      | typeEqual env vLhsTy vLhsTy' && typeEqual env vRhsTy vRhsTy' ->
        do let newEnv = extIsoEnv env var (ITyBase vLhsTy vRhsTy)
           (bodyTy', body') <- tcIso newEnv body bodyTy
           let otype = ITyFun vLhsTy vRhsTy bodyTy'
           let ov = IsoAnn (IsoLam var vLhsTy vRhsTy body') otype
           return (otype , ov)
    _ -> Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show (IsoLam var vLhsTy vRhsTy body)
tcIsoLambda _ node ty = Left $ moduleName ++ "Expected an iso lambda at " ++ show ty ++ ", got " ++ show node

-- >>> tcIso [] (IsoValue [(ValUnit, ExpVal ValUnit)]) unitToUnit
-- Right (Unit <-> Unit,{unit <-> unit})
-- >>> tcIso [] (IsoValue [(ValVar "x", ExpVal (ValVar "x"))]) (ITyBase BTyInt BTyInt)
-- Right (Int <-> Int,{x <-> x})
-- >>> tcIso [("X", Right unitToUnit)] (IsoVar "X") (ITyBase BTyInt BTyInt)
-- Left "Type Check: Expect Int <-> Int, got Unit <-> Unit in X"
-- >>> tcIso [] (IsoTrace (IsoValue cycleClauses)) qubitToQubit
-- Right ((Unit + Unit) <-> (Unit + Unit),trace {left left unit <-> right left unit; right left unit <-> left right unit; left right unit <-> left left unit; right right unit <-> right right unit})
-- >>> let qubitPlusQubit = BTySum qubit qubit
-- >>> let bodyType = ITyBase qubitPlusQubit qubitPlusQubit
-- >>> tcIso [] (IsoTrace (IsoValue cycleClauses)) bodyType
-- Left "Type Check: Expect ((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit)), got (Unit + Unit) <-> (Unit + Unit) in trace {left 0 <-> right 0; right 0 <-> left 1; left 1 <-> left 0; right 1 <-> right 1}"

-- The body of a trace.  A clause literal, as in `loop { clauses }`, has its type
-- read off the clauses.
tiTraceBody :: TypEnv -> Iso -> Result (IsoType, Iso)
tiTraceBody env (IsoValue pairs) = do
  ty <- loopBodyType pairs
  tcIso env (IsoValue pairs) ty
tiTraceBody env iso = tiIso env iso

-- >>> tiTraceBody [] (IsoValue [(exit0, ExpVal back0), (back0, ExpVal exit0)])
-- Right (((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit)),{left left unit <-> right left unit; right left unit <-> left left unit})
-- >>> tiTraceBody [("B", Right bodyType)] (IsoVar "B")
-- Right (((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit)),B)

-- The type of `trace iso`, given the type of `iso`: (a + c) <-> (b + c) gives
-- a <-> b, where the loop-back summand c has to be a finite type.
traceType :: IsoType -> Result IsoType
traceType (ITyBase (BTySum a c) (BTySum b c'))
  | not (typeEqual [] c c') =
    Left $ moduleName ++ "trace: the loop-back summands differ: " ++ show c ++ ", " ++ show c'
  | not (finiteType c) =
    Left $ moduleName ++ "trace: the loop-back summand " ++ show c ++
    " must not contain a list, Int or Mu type"
  | otherwise = return (ITyBase a b)
traceType ty =
  Left $ moduleName ++ "trace: expect an iso of type (a + c) <-> (b + c), got " ++ show ty

-- >>> traceType qubitToQubit
-- Right Unit <-> Unit
-- >>> traceType (ITyBase (BTySum BTyInt BTyUnit) (BTySum BTyInt qubit))
-- Left "Type Check: trace: the loop-back summands differ: Unit, (Unit + Unit)"
-- >>> traceType (ITyBase (BTySum BTyUnit BTyInt) (BTySum BTyUnit BTyInt))
-- Left "Type Check: trace: the loop-back summand Int must not contain a list, Int or Mu type"
-- >>> traceType unitToUnit
-- Left "Type Check: trace: expect an iso of type (a + c) <-> (b + c), got Unit <-> Unit"
-- >>> traceType bodyType
-- Right (Unit + Unit) <-> (Unit + Unit)

-- The type of loop { clauses }
-- A part of a type that the patterns of a loop show; Hole is a part that no
-- pattern shows.
data Part = Hole | PZero | PUnit | PSum Part Part | PProd Part Part

-- >>> Hole
-- ?
-- >>> PSum PUnit Hole
-- (Unit + ?)
-- >>> PProd (PSum PUnit PUnit) Hole
-- ((Unit + Unit) x ?)

instance Show Part where
  show Hole = "?"
  show PZero = "0"
  show PUnit = "Unit"
  show (PSum l r) = "(" ++ show l ++ " + " ++ show r ++ ")"
  show (PProd l r) = "(" ++ show l ++ " x " ++ show r ++ ")"

-- Combine compatible pieces of type information, filling either side's holes.
joinPart :: Part -> Part -> Maybe Part
joinPart Hole p = Just p
joinPart p Hole = Just p
joinPart PZero PZero = Just PZero
joinPart PUnit PUnit = Just PUnit
joinPart (PSum l r) (PSum l' r') = PSum <$> joinPart l l' <*> joinPart r r'
joinPart (PProd l r) (PProd l' r') = PProd <$> joinPart l l' <*> joinPart r r'
joinPart _ _ = Nothing

-- >>> joinPart Hole PUnit
-- Just Unit
-- >>> joinPart (PSum PUnit Hole) (PSum Hole PUnit)
-- Just (Unit + Unit)
-- >>> joinPart PUnit (PSum PUnit PUnit)
-- Nothing

-- The part of a type that a pattern shows; 0 and 1 are qubits.
patPart :: Value -> Result Part
patPart ValUnit = return PUnit
patPart (ValInt n) | n == 0 || n == 1 = return (PSum PUnit PUnit)
patPart (ValLInj v) = (\p -> PSum p Hole) <$> patPart v
patPart (ValRInj v) = PSum Hole <$> patPart v
patPart (ValPair l r) = PProd <$> patPart l <*> patPart r
patPart (ValVar _) = return Hole
patPart (ValAnn _ ty) = typePart ty
patPart v = Left $ moduleName ++ "loop: cannot read a finite type off the pattern " ++ show v

-- >>> patPart ValUnit
-- Right Unit
-- >>> patPart (ValVar "x")
-- Right ?
-- >>> patPart (ValInt 1)
-- Right (Unit + Unit)
-- >>> patPart (ValInt 2)
-- Left "Type Check: loop: cannot read a finite type off the pattern 2"
-- >>> patPart (ValLInj (ValVar "x"))
-- Right (? + ?)
-- >>> patPart (ValPair (ValInt 0) (ValVar "y"))
-- Right ((Unit + Unit) x ?)

-- Read the known shape of a supported finite type.
typePart :: BaseType -> Result Part
typePart BTyZero = return PZero
typePart BTyUnit = return PUnit
typePart (BTySum l r) = PSum <$> typePart l <*> typePart r
typePart (BTyProd l r) = PProd <$> typePart l <*> typePart r
typePart ty = Left $ moduleName ++ "loop: the type " ++ show ty ++ " is not finite"

-- >>> typePart qubit
-- Right (Unit + Unit)
-- >>> typePart BTyInt
-- Left "Type Check: loop: the type Int is not finite"

-- >>> typePart BTyZero >>= partType
-- Right 0

-- Convert a complete type shape to a base type, refusing unresolved holes.
partType :: Part -> Result BaseType
partType Hole = Left $ moduleName ++ "loop: the patterns do not determine the data type"
partType PZero = return BTyZero
partType PUnit = return BTyUnit
partType (PSum l r) = BTySum <$> partType l <*> partType r
partType (PProd l r) = BTyProd <$> partType l <*> partType r

-- >>> partType PUnit
-- Right Unit
-- >>> partType (PSum PUnit Hole)
-- Left "Type Check: loop: the patterns do not determine the data type"
-- >>> partType (PSum PUnit PUnit)
-- Right (Unit + Unit)

-- The summand of an exit or back pattern (True for back), and its data.
summand :: Value -> Result (Bool, Value)
summand (ValLInj v) = return (False, v)
summand (ValRInj v) = return (True, v)
summand (ValAnn v _) = summand v
summand v = Left $ moduleName ++ "loop: expect an exit or back pattern, given " ++ show v

-- >>> summand exit0
-- Right (False,0)
-- >>> summand (ValRInj (ValVar "x"))
-- Right (True,x)
-- >>> summand (ValInt 0)
-- Left "Type Check: loop: expect an exit or back pattern, given 0"

-- The values on the right of a clause.
leaves :: Exp -> [Value]
leaves (ExpVal v) = [v]
leaves (ExpLet _ _ _ e) = leaves e
leaves (ExpScale _ e) = leaves e
leaves (ExpPlus es) = concatMap leaves es

-- >>> leaves (ExpVal ValUnit)
-- [unit]
-- >>> leaves (ExpPlus [ExpScale 0.6 (ExpVal exit1), ExpScale 0.8 (ExpVal back1)])
-- [left 1,right 1]

-- The body of loop { clauses } has the type (D + D) <-> (D + D), where D is the
-- type of the data of every exit and back pattern.
loopBodyType :: [(Value, Exp)] -> Result IsoType
loopBodyType pairs = do
  sides <- mapM summand (concat [v : leaves e | (v, e) <- pairs])
  exitTy <- foldM (joinSide "exit") Hole =<< mapM patPart [v | (False, v) <- sides]
  backTy <- foldM (joinSide "back") Hole =<< mapM patPart [v | (True, v) <- sides]
  dataTy <- maybe (Left $ moduleName ++ "loop: the exit data type " ++ show exitTy ++
                   " and the back data type " ++ show backTy ++ " differ") return (joinPart exitTy backTy)
  d <- partType dataTy
  return $ ITyBase (BTySum d d) (BTySum d d)
  where
    -- Merge the type shapes seen on one tag, refusing incompatible shapes.
    joinSide side p q = maybe (Left $ moduleName ++ "loop: the " ++ side ++ " patterns have no common type: " ++
                               show p ++ " and " ++ show q) return (joinPart p q)

-- >>> loopBodyType [(ValLInj ValUnit, ExpVal (ValRInj ValUnit))]
-- Right (Unit + Unit) <-> (Unit + Unit)
-- >>> loopBodyType [(ValLInj (ValVar "x"), ExpVal (ValRInj (ValVar "x")))]
-- Left "Type Check: loop: the patterns do not determine the data type"
-- >>> loopBodyType [(exit0, ExpVal (ValRInj ValUnit))]
-- Left "Type Check: loop: the exit data type (Unit + Unit) and the back data type Unit differ"
-- >>> loopBodyType [(ValInt 0, ExpVal (ValInt 1))]
-- Left "Type Check: loop: expect an exit or back pattern, given 0"
-- >>> loopBodyType cycleClauses
-- Right ((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit))

-- In a position of type Qubit (Unit + Unit), 0 and 1 are left unit and right unit.
isQubitLit :: Int -> BaseType -> Bool
isQubitLit n ty = (n == 0 || n == 1) && ty == BTySum BTyUnit BTyUnit

-- >>> isQubitLit 0 qubit
-- True
-- >>> isQubitLit 2 qubit
-- False
-- >>> isQubitLit 1 BTyInt
-- False

-- Infer boundary types from the first clause and check the remaining clauses.
tiIsoPairs :: TypEnv -> [(Value, Exp)] -> Result (IsoType, [(Value, Exp)])
tiIsoPairs _ [] = Left $ moduleName ++ "There must be at least one pair of values in an iso, given zero!"
tiIsoPairs env (hd:tl) = do
  ((lhsTy,rhsTy),(v,e)) <- tiIsoPair env hd
  (ty,tl') <- tcIsoPairs env tl lhsTy rhsTy
  return (ty,(v,e):tl')

-- >>> tiIsoPairs [] []
-- Left "Type Check: There must be at least one pair of values in an iso, given zero!"
-- >>> tiIsoPairs [] [(ValInt 1, ExpVal (ValInt 2))]
-- Right (Int <-> Int,[(1,2)])
-- >>> tiIsoPairs [] [(ValAnn (ValVar "x") BTyInt, ExpVal (ValVar "x")), (ValInt 1, ExpVal (ValInt 2))]
-- Right (Int <-> Int,[(x,x),(1,2)])

-- Check every clause against the supplied input and output types.
tcIsoPairs :: TypEnv -> [(Value, Exp)] -> BaseType -> BaseType -> Result (IsoType, [(Value, Exp)])
tcIsoPairs _ [] lhsTy rhsTy = return (ITyBase lhsTy rhsTy,[])
tcIsoPairs env (hd:tl) lhsTy rhsTy = do
  ((lhsTy',rhsTy'),(v,e)) <- tcIsoPair env hd lhsTy rhsTy
  (ty,tl') <- tcIsoPairs env tl lhsTy' rhsTy'
  return (ty,(v,e):tl')

-- >>> tcIsoPairs [] [] BTyUnit BTyInt
-- Right (Unit <-> Int,[])
-- >>> tcIsoPairs [] flipLiterals qubit qubit
-- Right ((Unit + Unit) <-> (Unit + Unit),[(left unit,right unit),(right unit,left unit)])

-- Infer a clause's boundary types after typing the variables in its pattern.
tiIsoPair :: TypEnv -> (Value, Exp) -> Result ((BaseType, BaseType), (Value, Exp))
tiIsoPair env (lhs, rhs) = do
  ((lTy,lhs'),lBinds) <- tiVal env lhs
  let newEnv = extMultiBaseEnv env lBinds
  (rTy,rhs') <- tiExp newEnv rhs
  return ((lTy,rTy),(lhs',rhs'))

-- >>> tiIsoPair [] (ValUnit, ExpVal ValUnit)
-- Right ((Unit,Unit),(unit,unit))
-- >>> tiIsoPair [] (ValAnn (ValVar "x") BTyInt, ExpVal (ValVar "x"))
-- Right ((Int,Int),(x,x))

-- Check a clause's pattern and expression against the supplied boundary types.
tcIsoPair :: TypEnv -> (Value, Exp) -> BaseType -> BaseType -> Result ((BaseType, BaseType), (Value, Exp))
tcIsoPair env (lhs,rhs) lTy rTy = do
  ((lTy',lhs'),lBinds) <- tcVal env lhs lTy
  let newEnv = extMultiBaseEnv env lBinds
  (rTy',rhs') <- tcExp newEnv rhs rTy
  return ((lTy',rTy'),(lhs',rhs'))

-- >>> tcIsoPair [] (ValVar "x", ExpVal (ValVar "x")) BTyInt BTyInt
-- Right ((Int,Int),(x,x))
-- >>> tcIsoPair [] (ValVar "x", ExpVal (ValVar "y")) BTyInt BTyInt
-- Left "Type Check: Cannot find the base type variable \"y\""

-- Bidirectional type checking for Values
-- Return the type of the given value, the type annotated value, and all pattern
-- variables and the corresponding type in this value.
tiVal :: TypEnv -> Value -> Result ((BaseType, Value), [(String, BaseType)])
tiVal _ ValUnit = return ((BTyUnit, ValAnn ValUnit BTyUnit) , [])
tiVal _ (ValInt n) = return ((BTyInt, ValAnn (ValInt n) BTyInt) , [])
tiVal env (ValSuc n) = do
  ((_, n'), vars) <- tcVal env n BTyInt
  return ((BTyInt, ValAnn (ValSuc n') BTyInt) , vars)
tiVal _ ValEmpty = Left $ moduleName ++ "Type annotation is required for empty list!"
tiVal env (ValCons v vs) = do
  ((ty, v'), vars) <- tiVal env v
  ((_, vs'), vars') <- tcVal env vs (BTyList ty)
  return ((BTyList ty, ValAnn (ValCons v' vs') (BTyList ty)), vars ++ vars')
tiVal _ (ValVar var) = Left $ moduleName ++ "Type annotation is required for a single pattern var " ++ var ++ "!"
tiVal _ (ValLInj v) = Left $ moduleName ++ "Type annotation is required for a Left value " ++ show v ++ "!"
tiVal _ (ValRInj v) = Left $ moduleName ++ "Type annotation is required for a Right value " ++ show v ++ "!"
tiVal env (ValPair l r) = do
  ((lTy,l'),lBinds) <- tiVal env l
  ((rTy,r'),rBinds) <- tiVal env r
  let otype = BTyProd lTy rTy
  let ov = ValAnn (ValPair l' r') otype
  return ((otype , ov), lBinds ++ rBinds)
tiVal env (ValAnn v ty) = tcVal env v ty

-- >>> tiVal [] ValUnit
-- Right ((Unit,unit),[])
-- >>> tiVal [] (ValVar "x")
-- Left "Type Check: Type annotation is required for a single pattern var x!"
-- >>> tiVal [] (ValPair (ValInt 1) (ValAnn (ValVar "x") BTyUnit))
-- Right (((Int x Unit),<1, x>),[("x",Unit)])

-- Check a pattern's type and return its typed variable bindings.
tcVal :: TypEnv -> Value -> BaseType -> Result ((BaseType, Value), [(String, BaseType)])
tcVal env ValUnit ty =
  if typeEqual env BTyUnit ty
  then return ((BTyUnit , ValAnn ValUnit BTyUnit) , [])
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyUnit ++ " in " ++ show TmUnit
tcVal env (ValInt n) ty | isQubitLit n ty = tcVal env (if n == 0 then ValLInj ValUnit else ValRInj ValUnit) ty
tcVal env (ValInt n) ty =
  if typeEqual env BTyInt ty
  then return ((BTyInt , ValAnn (ValInt n) BTyInt) , [])
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyInt ++ " in " ++ show (TmInt n)
tcVal env (ValSuc n) ty = do
  ((ty', n') , vars) <- tcVal env n ty
  if typeEqual env BTyInt ty'
  then return ((ty, ValAnn (ValSuc n') BTyInt) , vars)
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyInt ++ " in " ++ show (ValSuc n)
tcVal _ ValEmpty (BTyList ty) = return ((BTyList ty, ValAnn ValEmpty (BTyList ty)) , [])
tcVal env (ValCons v vs) (BTyList ty) = do
  ((_, v') , vars) <- tcVal env v ty
  ((_, vs') , vars') <- tcVal env vs (BTyList ty)
  return ((BTyList ty, ValAnn (ValCons v' vs') (BTyList ty)) , vars ++ vars')
-- special case, Var is a pattern
tcVal _ (ValVar var) ty = return ((ty, ValAnn (ValVar var) ty), [(var , ty)])
tcVal env (ValLInj tm) (BTySum lTy rTy) = do
  ((lTy',tm'),binds) <- tcVal env tm lTy
  let otype = BTySum lTy' rTy
  let ov = ValAnn (ValLInj tm') otype
  return ((otype, ov) , binds)
tcVal env (ValRInj tm) (BTySum lTy rTy) = do
  ((rTy',tm'),binds) <- tcVal env tm rTy
  let otype = BTySum lTy rTy'
  let ov = ValAnn (ValRInj tm') otype
  return ((otype, ov) , binds)
tcVal env (ValPair lhs rhs) (BTyProd lTy rTy) = do
  ((lTy',lhs'),lBinds) <- tcVal env lhs lTy
  ((rTy',rhs'),rBinds) <- tcVal env rhs rTy
  let otype = BTyProd lTy' rTy'
  let ov = ValAnn (ValPair lhs' rhs') otype
  return ((otype, ov) , lBinds ++ rBinds)
tcVal env (ValAnn v ty) ty' =
  if typeEqual env ty ty'
  then tcVal env v ty'
  else Left $ moduleName ++ "Expect " ++ show v ++ " to have type " ++ show ty ++ ", conflict with " ++ show ty'
tcVal _ tm ty = Left $ moduleName ++ "Expect " ++ show tm ++ " to have type " ++ show ty

-- >>> tcVal [] (ValVar "x") BTyInt
-- Right ((Int,x),[("x",Int)])
-- >>> tcVal [] (ValInt 1) qubit
-- Right (((Unit + Unit),right unit),[])
-- >>> tcVal [] (ValPair (ValVar "a") (ValRInj (ValVar "b"))) (BTyProd BTyInt (BTySum BTyUnit BTyInt))
-- Right (((Int x (Unit + Int)),<a, right b>),[("a",Int),("b",Int)])
-- >>> tcVal [] ValUnit BTyInt
-- Left "Type Check: Expect Int, got Unit in unit"

-- Bidirectional type checking for Values (Non-pattern)
-- Return the type of the given value.
tiValNoPat :: TypEnv -> Value -> Result (BaseType , Value)
tiValNoPat _ ValUnit = return (BTyUnit , ValAnn ValUnit BTyUnit)
tiValNoPat _ (ValInt n) = return (BTyInt , ValAnn (ValInt n) BTyInt)
tiValNoPat env (ValSuc n) = do
  (_, n') <- tcValNoPat env n BTyInt
  return (BTyInt , ValAnn (ValSuc n') BTyInt)
tiValNoPat _ ValEmpty = Left $ moduleName ++ "Type annotation is required for empty list!"
tiValNoPat env (ValCons v vs) = do
  (ty, v') <- tiValNoPat env v
  (_, vs') <- tcValNoPat env vs (BTyList ty)
  return (BTyList ty, ValAnn (ValCons v' vs') (BTyList ty))
tiValNoPat env (ValVar var) = do
  ty <- lookupBaseType env var
  return (ty , ValAnn (ValVar var) ty)
tiValNoPat _ (ValLInj v) =
  Left $ moduleName ++ "Type annotation is required for a Left value " ++ show v ++ "!"
tiValNoPat _ (ValRInj v) =
  Left $ moduleName ++ "Type annotation is required for a Right value " ++ show v ++ "!"
tiValNoPat env (ValPair l r) = do
  (lTy, l') <- tiValNoPat env l
  (rTy, r') <- tiValNoPat env r
  let otype = BTyProd lTy rTy
  let ov = ValAnn (ValPair l' r') otype
  return (otype, ov)
tiValNoPat env (ValAnn v ty) = tcValNoPat env v ty

-- >>> tiValNoPat [("x", Left BTyInt)] (ValVar "x")
-- Right (Int,x)
-- >>> tiValNoPat [] (ValVar "x")
-- Left "Type Check: Cannot find the base type variable \"x\""
-- >>> tiValNoPat [] (ValPair (ValInt 1) ValUnit)
-- Right ((Int x Unit),<1, unit>)

-- Check a value's type using existing variable bindings.
tcValNoPat :: TypEnv -> Value -> BaseType -> Result (BaseType , Value)
tcValNoPat env ValUnit ty =
  if typeEqual env BTyUnit ty
  then return (BTyUnit , ValAnn ValUnit BTyUnit)
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyUnit ++ " in " ++ show TmUnit
tcValNoPat env (ValInt n) ty | isQubitLit n ty = tcValNoPat env (if n == 0 then ValLInj ValUnit else ValRInj ValUnit) ty
tcValNoPat env (ValInt n) ty =
  if typeEqual env BTyInt ty
  then return (BTyInt , ValAnn (ValInt n) BTyInt)
  else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show BTyInt ++ " in " ++ show (TmInt n)
tcValNoPat env (ValSuc n) ty = do
  (ty', n') <- tcValNoPat env n BTyInt
  if typeEqual env BTyInt ty
    then return (BTyInt , ValAnn (ValSuc n') BTyInt)
    else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show ty' ++ " in " ++ show (ValSuc n)
tcValNoPat _ ValEmpty (BTyList ty) = return (BTyList ty , ValAnn ValEmpty (BTyList ty))
tcValNoPat env (ValCons v vs) (BTyList ty) = do
  (_, v') <- tcValNoPat env v ty
  (_, vs') <- tcValNoPat env vs (BTyList ty)
  return (BTyList ty , ValAnn (ValCons v' vs') (BTyList ty))
tcValNoPat env (ValVar var) ty = do
  ty' <- lookupBaseType env var
  if typeEqual env ty' ty
    then return (ty , ValAnn (ValVar var) ty)
    else Left $ moduleName ++ "Expect " ++ show ty ++ ", got " ++ show ty' ++ " in " ++ show (ValVar var)
tcValNoPat env (ValLInj tm) (BTySum lTy rTy) = do
  (_, tm') <- tcValNoPat env tm lTy
  let otype = BTySum lTy rTy
  let ov = ValAnn (ValLInj tm') otype
  return (otype , ov)
tcValNoPat env (ValRInj tm) (BTySum lTy rTy) = do
  (_, tm') <- tcValNoPat env tm rTy
  let otype = BTySum lTy rTy
  let ov = ValAnn (ValRInj tm') otype
  return (otype , ov)
tcValNoPat env (ValPair lhs rhs) (BTyProd lTy rTy) = do
  (_, lhs') <- tcValNoPat env lhs lTy
  (_, rhs') <- tcValNoPat env rhs rTy
  let otype = BTyProd lTy rTy
  let ov = ValAnn (ValPair lhs' rhs') otype
  return (otype , ov)
tcValNoPat env (ValAnn v ty) ty' =
  if typeEqual env ty ty'
  then tcValNoPat env v ty'
  else Left $ moduleName ++ "Expect " ++ show v ++ " to have type " ++ show ty ++ ", conflict with " ++ show ty'
tcValNoPat _ tm ty =
  Left $ moduleName ++ "Expect " ++ show tm ++ " to have type " ++ show ty

-- >>> tcValNoPat [] (ValInt 0) qubit
-- Right ((Unit + Unit),left unit)
-- >>> tcValNoPat [("x", Left BTyInt)] (ValVar "x") BTyUnit
-- Left "Type Check: Expect Unit, got Int in x"
-- >>> tcValNoPat [("y", Left qubit)] (ValRInj (ValVar "y")) (BTySum BTyUnit qubit)
-- Right ((Unit + (Unit + Unit)),right y)

-- Bidirectional type checking for Exps
-- Infer an expression's result type and annotate its local iso applications.
tiExp :: TypEnv -> Exp -> Result (BaseType, Exp)
tiExp env (ExpVal val) = do
  (ty,val') <- tiValNoPat env val
  return (ty,ExpVal val')
tiExp env (ExpLet pat iso pat' body) = do
  -- remove all preceding base variables from the environment
  (isoTy, iso') <- tiIso (removeBaseVar env) iso
  (randTy, rstTy) <- tcRator iso' isoTy
  _ <- tcRhsPat env randTy pat'
  newEnv <- extPatEnv env pat rstTy
  (bodyTy',body') <- tiExp newEnv body
  return (bodyTy', ExpLet pat iso' pat' body')
tiExp env (ExpScale s e) = do
  (ty, e') <- tiExp env e
  return (ty, ExpScale s e')
tiExp _ (ExpPlus []) = Left $ moduleName ++ "Given zero operand, cannot infer the type of an ExpPlus expression!"
tiExp env (ExpPlus (e:es)) = do
  (lhsTy,e') <- tiExp env e
  (_,es') <- tcExps env es lhsTy
  return (lhsTy, ExpPlus (e':es'))

-- >>> tiExp [] (ExpVal ValUnit)
-- Right (Unit,unit)
-- >>> tiExp [] (ExpPlus [])
-- Left "Type Check: Given zero operand, cannot infer the type of an ExpPlus expression!"
-- >>> tiExp [("y", Left BTyInt)] (ExpScale 0.6 (ExpVal (ValVar "y")))
-- Right (Int,(0.6 :+ 0.0) * y)
-- >>> tiExp [("X", Right (ITyBase BTyInt BTyInt)), ("x", Left BTyInt)] (ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") (ExpVal (ValVar "y")))
-- Right (Int,let y = X x in y)

-- Check all expressions in a superposition against one result type.
tcExps :: TypEnv -> [Exp] -> BaseType -> Result (BaseType, [Exp])
tcExps _ [] ty = return (ty, [])
tcExps env (e:es) ty = do
  (_,e') <- tcExp env e ty
  (_,es') <- tcExps env es ty
  return (ty, e':es')

-- >>> tcExps [] [] BTyUnit
-- Right (Unit,[])
-- >>> tcExps [] [ExpVal ValUnit, ExpVal (ValInt 1)] BTyUnit
-- Left "Type Check: Expect Unit, got Int in 1"

-- Check an expression and its alternatives against the expected result type.
tcExp :: TypEnv -> Exp -> BaseType -> Result (BaseType, Exp)
tcExp env (ExpVal val) ty = do
  (_,val') <- tcValNoPat env val ty
  return (ty,ExpVal val')
tcExp env (ExpLet pat iso pat' body) ty = do
  -- remove all preceding base variables from the environment
  (isoTy, iso') <- tiIso (removeBaseVar env) iso
  (randTy, rstTy) <- tcRator iso' isoTy
  _ <- tcRhsPat env randTy pat'
  newEnv <- extPatEnv env pat rstTy
  (_, body') <- tcExp newEnv body ty
  return (ty, ExpLet pat iso' pat' body')
tcExp env (ExpScale s e) ty = do
  (_,e') <- tcExp env e ty
  return (ty,ExpScale s e')
tcExp env (ExpPlus es) ty = do
  (_,es') <- tcExps env es ty
  return (ty,ExpPlus es')

-- >>> tcExp [] (ExpVal (ValInt 1)) qubit
-- Right ((Unit + Unit),right unit)
-- >>> tcExp [] (ExpPlus [ExpScale 0.6 (ExpVal (ValInt 0)), ExpScale 0.8 (ExpVal (ValInt 1))]) qubit
-- Right ((Unit + Unit),((0.6 :+ 0.0) * left unit + (0.8 :+ 0.0) * right unit))
-- >>> let superposeY = ExpPlus [ExpScale 0.6 (ExpVal (ValLInj (ValVar "y"))), ExpScale 0.8 (ExpVal (ValRInj (ValVar "y")))]
-- >>> tcExp [("X", Right qubitToQubit), ("x", Left qubit)] (ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") superposeY) qubitPlusQubit
-- Right (((Unit + Unit) + (Unit + Unit)),let y = X x in ((0.6 :+ 0.0) * left y + (0.8 :+ 0.0) * right y))

-- Read a first-order iso's domain and codomain, refusing higher-order operators.
tcRator :: (Show a) => a -> IsoType -> Result (BaseType , BaseType)
tcRator rator ratorTy =
  case ratorTy of
    ITyBase lT rT -> return (lT , rT)
    _ -> Left $ moduleName ++ "The operator " ++ show rator ++ " should be an IsoBase, got " ++ show ratorTy

-- >>> tcRator "X" (ITyBase BTyUnit BTyInt)
-- Right (Unit,Int)
-- >>> tcRator "F" (ITyFun BTyUnit BTyUnit (ITyBase BTyInt BTyInt))
-- Left "Type Check: The operator \"F\" should be an IsoBase, got (Unit <-> Unit) -> Int <-> Int"

-- Check the value variables and constructors assembling a local iso argument.
tcRhsPat :: TypEnv -> BaseType -> Pattern -> Result BaseType
tcRhsPat _ BTyUnit PtUnit = return BTyUnit
tcRhsPat env (BTyProd a b) (PtPair p q) = do
  _ <- tcRhsPat env a p
  _ <- tcRhsPat env b q
  return (BTyProd a b)
tcRhsPat env ty (PtSingleVar var) = do
  ty' <- lookupBaseType env var
  if typeEqual env ty ty'
    then return ty
    else Left $ moduleName ++ "Invalid pattern type " ++ show ty' ++ ", expect " ++ show ty
tcRhsPat env ty (PtMultiVar [var]) = do
  ty' <- lookupBaseType env var
  if typeEqual env ty ty'
    then return ty
    else Left $ moduleName ++ "Invalid pattern type " ++ show ty' ++ ", expect " ++ show ty
tcRhsPat env (BTyProd hd tl) (PtMultiVar (var : vars)) = do
  hd' <- lookupBaseType env var
  tl' <- tcRhsPat env tl (PtMultiVar vars)
  let ty' = BTyProd hd' tl'
  if typeEqual env (BTyProd hd tl) ty'
    then return (BTyProd hd tl)
    else Left $ moduleName ++ "Invalid pattern type " ++ show ty' ++ ", expect " ++ show (BTyProd hd tl)
tcRhsPat _ _ pat = Left $ moduleName ++ "Invalid pattern " ++ show pat

-- >>> tcRhsPat [("x", Left BTyInt)] BTyInt (PtSingleVar "x")
-- Right Int
-- >>> tcRhsPat [("x", Left BTyUnit)] BTyInt (PtSingleVar "x")
-- Left "Type Check: Invalid pattern type Unit, expect Int"
-- >>> tcRhsPat [("x", Left BTyInt), ("y", Left BTyUnit)] (BTyProd BTyInt BTyUnit) (PtMultiVar ["x", "y"])
-- Right (Int x Unit)

-- Helper functions
-- Compare iso types by their written type structure.
isoTypeEqual :: TypEnv -> IsoType -> IsoType -> Bool
isoTypeEqual _ ty ty' = ty == ty'

-- >>> isoTypeEqual [] unitToUnit unitToUnit
-- True
-- >>> isoTypeEqual [] unitToUnit (ITyBase BTyInt BTyInt)
-- False

-- Compare base types by their written type structure.
typeEqual :: TypEnv -> BaseType -> BaseType -> Bool
typeEqual _ ty ty' = ty == ty'

-- >>> typeEqual [] BTyUnit BTyInt
-- False
-- >>> typeEqual [] (BTyVar "a") (BTyVar "a")
-- True

-- The empty environment of value and iso types.
emptyTypEnv :: TypEnv
emptyTypEnv = []

-- >>> emptyTypEnv
-- []

-- Find a value variable's base type, or report that it is unbound.
lookupBaseType :: TypEnv -> String -> Result BaseType
lookupBaseType env var = case lookup var [(x, ty) | (x, Left ty) <- env] of
  Just bTy -> return bTy
  _ -> Left $ moduleName ++ "Cannot find the base type variable " ++ show var

-- >>> lookupBaseType [("x", Left BTyInt)] "x"
-- Right Int
-- >>> lookupBaseType [("x", Right unitToUnit)] "x"
-- Left "Type Check: Cannot find the base type variable \"x\""

-- Find an iso variable's type, or report that it is unbound.
lookupIsoType :: TypEnv -> String -> Result IsoType
lookupIsoType env var = case lookup var [(x, ty) | (x, Right ty) <- env] of
  Just iTy -> return iTy
  _ -> Left $ moduleName ++ "Cannot find the iso variable " ++ show var

-- >>> lookupIsoType [("X", Right unitToUnit)] "X"
-- Right Unit <-> Unit
-- >>> lookupIsoType [] "X"
-- Left "Type Check: Cannot find the iso variable \"X\""

-- Add an iso name and its type to the current scope.
extIsoEnv :: TypEnv -> String -> IsoType -> TypEnv
extIsoEnv env var ty = (var, Right ty) : env

-- >>> extIsoEnv [] "X" unitToUnit
-- [("X",Right Unit <-> Unit)]

-- Add a value variable and its type to the current scope.
extBaseEnv :: TypEnv -> String -> BaseType -> TypEnv
extBaseEnv env var ty = (var , Left ty) : env

-- >>> extBaseEnv [("y", Left BTyInt)] "x" BTyUnit
-- [("x",Left Unit),("y",Left Int)]

-- Add several typed value variables to the current scope.
extMultiBaseEnv :: TypEnv -> [(String , BaseType)] -> TypEnv
extMultiBaseEnv env binds = map f binds ++ env where
  -- Mark each new binding as a value variable rather than an iso.
  f (x,y) = (x, Left y)

-- >>> extMultiBaseEnv [] []
-- []
-- >>> extMultiBaseEnv [("z", Left BTyInt)] [("x", BTyUnit), ("y", BTyInt)]
-- [("x",Left Unit),("y",Left Int),("z",Left Int)]

-- Bind the variables of a local result pattern at its output type.
extPatEnv :: TypEnv -> Pattern -> BaseType -> Result TypEnv
extPatEnv env PtUnit BTyUnit = return env
extPatEnv env (PtPair p q) (BTyProd a b) = do
  first <- extPatEnv env p a
  extPatEnv first q b
extPatEnv _ pat@(PtUnit) ty = Left $ moduleName ++ "Invalid result binder " ++ show pat ++ " for " ++ show ty
extPatEnv _ pat@(PtPair _ _) ty = Left $ moduleName ++ "Invalid result binder " ++ show pat ++ " for " ++ show ty
extPatEnv env (PtSingleVar var) ty = return $ extBaseEnv env var ty
extPatEnv env (PtMultiVar vars) ty = extend env vars ty where
  -- Bind flat-tuple names along their right-nested product type.
  extend env' [var] ty' = return $ extBaseEnv env' var ty'
  extend env' (var : vars') (BTyProd lhsTy rhsTy) =
    extend (extBaseEnv env' var lhsTy) vars' rhsTy
  extend _ _ _ = Left $ moduleName ++ "The number of pattern variables " ++ show vars ++ " don't match the type " ++ show ty

-- >>> extPatEnv [] (PtSingleVar "x") BTyUnit
-- Right [("x",Left Unit)]
-- >>> extPatEnv [] (PtMultiVar ["x", "y"]) (BTyProd BTyUnit BTyInt)
-- Right [("y",Left Int),("x",Left Unit)]
-- >>> extPatEnv [] (PtMultiVar ["x", "y", "z"]) (BTyProd BTyUnit BTyInt)
-- Left "Type Check: The number of pattern variables [\"x\",\"y\",\"z\"] don't match the type (Unit x Int)"
