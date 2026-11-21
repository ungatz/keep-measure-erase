-- | Check the use of pattern variables on each branch of a clause.

{-# LANGUAGE TupleSections #-}
module LinearCheck (linearCheckDefsPg) where

import Data.Foldable
import Syntax
import qualified Data.Set as Set

-- Prefix refusals about variable binding and use.
moduleName :: String
moduleName = "Linear Check: "

-- >>> moduleName
-- "Linear Check: "

-- Check variable use in every definition and the final program, preserving both.
linearCheckDefsPg :: (Definitions, Program) -> Result (Definitions, Program)
linearCheckDefsPg (defs, pg) = do
  defs' <- lcDefs defs
  pg' <- linearCheck pg
  return (defs', pg')

-- >>> linearCheckDefsPg ([], PgTm TmUnit)
-- Right ([],unit)
-- >>> let dupClauses = [(ValVar "x", ExpVal (ValPair (ValVar "x") (ValVar "x")))]
-- >>> linearCheckDefsPg ([("dup", IsoValue dupClauses)], PgTm TmUnit)
-- Left "Linear Check: Variable \"x\" is used more than once!"
-- >>> readFile "examples/loops/clauses/rus.iso" >>= print . fmap snd . (\text -> FlatParser.parseDefsPg text >>= Reduce.foldDefsPg >>= TypeCheck.typeInferDefsPg >>= linearCheckDefsPg)
-- Right trace rusBody

-- Check each named iso with no surrounding base-variable bindings.
lcDefs :: Definitions -> Result Definitions
lcDefs [] = return []
lcDefs ((var,iso):defs) = do
  defs' <- lcDefs defs
  _ <- lcIso [] iso
  return ((var,iso):defs')

-- >>> lcDefs []
-- Right []
-- >>> lcDefs [("X", IsoValue [(ValVar "x", ExpVal (ValVar "x"))])]
-- Right [("X",{x <-> x})]
-- >>> lcDefs [("dup", IsoValue dupClauses)]
-- Left "Linear Check: Variable \"x\" is used more than once!"

-- Check a standalone program starting with no base-variable bindings.
linearCheck :: Program -> Result Program
linearCheck = linearCheckEnv []

-- >>> linearCheck (PgTm TmUnit)
-- Right unit
-- >>> linearCheck (PgIs (IsoValue [(ValPair (ValVar "x") (ValVar "y"), ExpVal (ValPair (ValVar "y") (ValVar "x")))]))
-- Right {<x, y> <-> <y, x>}
-- >>> linearCheck (PgIs (IsoValue [(ValVar "x", ExpPlus [ExpVal (ValLInj (ValVar "x")), ExpVal (ValRInj (ValVar "x"))])]))
-- Right {x <-> (left x + right x)}

-- Check a program's variable uses and require its surrounding bindings to remain in place.
linearCheckEnv :: LinearEnv -> Program -> Result Program
linearCheckEnv env (PgTm tm) = do
  env' <- lcTm env tm
  if sameVars env' env
    then return (PgTm tm)
    else Left $ moduleName ++ "Impossible case in linear check: an environment is not restored!"
linearCheckEnv env (PgIs iso) = do
  env' <- lcIso env iso
  if sameVars env' env
    then return (PgIs iso)
    else Left $ moduleName ++ "Impossible case in linear check: an environment is not restored!"

-- >>> linearCheckEnv [("x", 0)] (PgTm (TmVar "x"))
-- Right x
-- >>> linearCheckEnv [] (PgTm (TmVar "x"))
-- Left "Linear Check: \"x\" not found!"

-- Compare binding names and order, allowing their usage counts to change.
sameVars :: LinearEnv -> LinearEnv -> Bool
sameVars env env' = map fst env == map fst env'

-- >>> sameVars [("x", 0)] [("x", 1)]
-- True
-- >>> sameVars [("x", 0)] []
-- False

-- Track a term's variable uses, removing local bindings after checking their bodies.
lcTm :: LinearEnv -> Term -> Result LinearEnv
lcTm env TmUnit = return env
lcTm env (TmInt _) = return env
lcTm env (TmSuc tm) = lcTm env tm
lcTm env TmEmpty = return env
lcTm env (TmCons v vs) = do
  env' <- lcTm env v
  lcTm env' vs
lcTm env (TmVar var) = increEnv env var
lcTm env (TmLInj tm) = lcTm env tm
lcTm env (TmRInj tm) = lcTm env tm
lcTm env (TmPair l r) = do
  env' <- lcTm env l
  lcTm env' r
lcTm env (TmIsoApp iso tm) = do
  env' <- lcIso env iso
  lcTm env' tm
lcTm env (TmLet pat rhs body) = do
  env' <- lcTm env rhs
  env'' <- extendPat env' pat
  env''' <- lcTm env'' body
  dropPat env''' pat
lcTm env (TmScale _ tm) = lcTm env tm
lcTm env (TmPlus []) = return [(x, 1) | (x, _) <- env]
lcTm env (TmPlus (tm:tms)) = do
  used <- lcTm env tm
  alternatives <- mapM (lcTm env) tms
  if all (== used) alternatives then return used
    else Left $ moduleName ++ "Alternatives must use the same variables"
lcTm env (TmAnn tm _) = lcTm env tm

-- >>> lcTm [] TmUnit
-- Right []
-- >>> lcTm [("x", 0)] (TmVar "x")
-- Right [("x",1)]
-- >>> lcTm [("x", 0)] (TmPair (TmVar "x") (TmVar "x"))
-- Left "Linear Check: Variable \"x\" is used more than once!"
-- >>> lcTm [] (TmLet (PtMultiVar ["a", "b"]) (TmPair TmUnit TmUnit) (TmPair (TmVar "b") (TmVar "a")))
-- Right []

-- Check an iso's bodies while tracking uses of surrounding base variables.
lcIso :: LinearEnv -> Iso -> Result LinearEnv
lcIso env (IsoValue pairs) = lcIsoPairs env pairs
lcIso env (IsoVar _) = return env
-- iso var binding is ignored
lcIso env (IsoLam _ _ _ body) = lcIso env body
lcIso env (IsoApp rator rand) = do
  env' <- lcIso env rand
  lcIso env' rator
lcIso env (IsoFix _ _ _ body) = lcIso env body
lcIso env (IsoTrace iso) = lcIso env iso
lcIso env (IsoSeq f g) = lcIso env f >>= (`lcIso` g)
lcIso env (IsoSum f g) = lcIso env f >>= (`lcIso` g)
lcIso env (IsoTensor f g) = lcIso env f >>= (`lcIso` g)
lcIso env (IsoDagger f) = lcIso env f
lcIso env (IsoAnn iso _) = lcIso env iso

-- >>> lcIso [] (IsoVar "X")
-- Right []
-- >>> lcIso [] (IsoValue dupClauses)
-- Left "Linear Check: Variable \"x\" is used more than once!"
-- >>> lcIso [] (IsoTrace (IsoValue [(ValLInj (ValVar "x"), ExpVal (ValRInj (ValVar "x"))), (ValRInj (ValVar "x"), ExpVal (ValLInj (ValVar "x")))]))
-- Right []

-- Check clauses in order, carrying the surrounding variable counts.
lcIsoPairs :: LinearEnv -> [(Value, Exp)] -> Result LinearEnv
lcIsoPairs = foldlM lcIsoPair

-- >>> lcIsoPairs [] []
-- Right []
-- >>> lcIsoPairs [] [(ValVar "x", ExpVal (ValVar "x")), (ValVar "y", ExpVal (ValVar "z"))]
-- Left "Linear Check: \"z\" not found!"

-- Bind a clause's pattern variables and require their one use in its expression.
lcIsoPair :: LinearEnv -> (Value, Exp) -> Result LinearEnv
lcIsoPair env (v, e) = do
  let vars = lcVal env v
  env' <- extendPat env (PtMultiVar vars)
  env'' <- lcExp env' e
  dropPat env'' (PtMultiVar vars)

-- >>> lcIsoPair [] (ValUnit, ExpVal ValUnit)
-- Right []
-- >>> lcIsoPair [] (ValPair (ValVar "x") (ValVar "x"), ExpVal ValUnit)
-- Left "patterns have duplicate variables: [\"x\",\"x\"]"

-- List the variables a value pattern binds, retaining repeated names for duplicate checks.
lcVal :: LinearEnv -> Value -> [String]
lcVal _ ValUnit = []
lcVal _ (ValInt _) = []
lcVal env (ValSuc v) = lcVal env v
lcVal _ ValEmpty = []
lcVal env (ValCons v vs) = vars ++ vars' where
  vars = lcVal env v
  vars' = lcVal env vs
lcVal _ (ValVar var) = [var]
lcVal env (ValLInj v) = lcVal env v
lcVal env (ValRInj v) = lcVal env v
lcVal env (ValPair l r) = lVars ++ rVars where
  lVars = lcVal env l
  rVars = lcVal env r
lcVal env (ValAnn v _) = lcVal env v

-- >>> lcVal [] ValUnit
-- []
-- >>> lcVal [] (ValPair (ValVar "x") (ValLInj (ValVar "y")))
-- ["x","y"]

-- Track an expression's variable uses and require equal usage counts across alternatives.
lcExp :: LinearEnv -> Exp -> Result LinearEnv
lcExp env (ExpVal val) = lcValNoPat env val
lcExp env (ExpLet pat iso pat' body) = do
  _ <- lcIso [] iso
  env'' <- lcRhsPat env pat'
  env''' <- extendPat env'' pat
  env'''' <- lcExp env''' body
  dropPat env'''' pat
lcExp env (ExpScale _ e) = lcExp env e
lcExp env (ExpPlus []) = return [(x, 1) | (x, _) <- env]
lcExp env (ExpPlus (e:es)) = do
  used <- lcExp env e
  alternatives <- mapM (lcExp env) es
  if all (== used) alternatives
    then return used
    else Left $ moduleName ++ "Alternatives must use the same variables"

-- >>> lcExp [("x", 0)] (ExpVal (ValVar "x"))
-- Right [("x",1)]
-- >>> lcExp [("x", 0)] (ExpPlus [ExpVal (ValLInj (ValVar "x")), ExpScale 0.5 (ExpVal (ValRInj (ValVar "x")))])
-- Right [("x",1)]
-- >>> lcExp [("x", 0)] (ExpPlus [ExpVal (ValVar "x"), ExpVal ValUnit])
-- Left "Linear Check: Alternatives must use the same variables"
-- >>> lcExp [("x", 0)] (ExpLet (PtSingleVar "y") (IsoVar "X") (PtSingleVar "x") (ExpVal (ValPair (ValVar "y") (ValVar "x"))))
-- Left "Linear Check: Variable \"x\" is used more than once!"

-- Consume the variables supplying an iso argument, following the pattern's product shape.
lcRhsPat :: LinearEnv -> Pattern -> Result LinearEnv
lcRhsPat env PtUnit = return env
lcRhsPat env (PtPair p q) = lcRhsPat env p >>= (`lcRhsPat` q)
lcRhsPat env (PtSingleVar var) = increEnv env var
lcRhsPat env (PtMultiVar []) = return env
lcRhsPat env (PtMultiVar (var:vars)) = do
  env' <- increEnv env var
  lcRhsPat env' (PtMultiVar vars)

-- >>> lcRhsPat [("x", 0)] (PtSingleVar "x")
-- Right [("x",1)]
-- >>> lcRhsPat [("x", 1)] (PtSingleVar "x")
-- Left "Linear Check: Variable \"x\" is used more than once!"
-- >>> lcRhsPat [("x", 0), ("y", 0)] (PtMultiVar ["x", "y"])
-- Right [("x",1),("y",1)]

-- Consume the variables read by a value on an expression's right side.
lcValNoPat :: LinearEnv -> Value -> Result LinearEnv
lcValNoPat env ValUnit = return env
lcValNoPat env (ValInt _) = return env
lcValNoPat env (ValSuc v) = lcValNoPat env v
lcValNoPat env ValEmpty = return env
lcValNoPat env (ValCons v vs) = do
  env' <- lcValNoPat env v
  lcValNoPat env' vs
lcValNoPat env (ValVar var) = increEnv env var
lcValNoPat env (ValLInj v) = lcValNoPat env v
lcValNoPat env (ValRInj v) = lcValNoPat env v
lcValNoPat env (ValPair l r) = do
  env' <- lcValNoPat env l
  lcValNoPat env' r
lcValNoPat env (ValAnn v _) = lcValNoPat env v

-- >>> lcValNoPat [] ValUnit
-- Right []
-- >>> lcValNoPat [("x", 0)] (ValPair (ValVar "x") (ValVar "x"))
-- Left "Linear Check: Variable \"x\" is used more than once!"

-- Helper functions
-- Mark a variable as used, refusing an absent name or a second use.
increEnv :: LinearEnv -> String -> Result LinearEnv
increEnv [] var = Left $ moduleName ++ show var ++ " not found!"
increEnv ((var',n):tl) var
  | var' == var =
      if n > 0
      then Left $ moduleName ++ "Variable " ++ show var ++ " is used more than once!"
      else return ((var', n + 1):tl)
increEnv ((var',n):tl) var = do
  env' <- increEnv tl var
  return $ (var',n):env'

-- >>> increEnv [] "x"
-- Left "Linear Check: \"x\" not found!"
-- >>> increEnv [("x", 0)] "x"
-- Right [("x",1)]
-- >>> increEnv [("y", 0), ("x", 1)] "x"
-- Left "Linear Check: Variable \"x\" is used more than once!"

-- Add unused bindings for a pattern, refusing repeated names within the pattern.
extendPat :: LinearEnv -> Pattern -> Result LinearEnv
extendPat env PtUnit = return env
extendPat env (PtPair p q) = extendPat env (PtMultiVar (patternNames p ++ patternNames q))
extendPat env (PtSingleVar var)
  | Just 0 <- lookup var env = Left $ moduleName ++ "Result binder shadows an available variable: " ++ var
  | otherwise = return $ (var, 0):env
extendPat env (PtMultiVar vars)
  | any (\var -> lookup var env == Just 0) vars =
    Left $ moduleName ++ "Result binder shadows an available variable"
  | Set.size (Set.fromList vars) == length vars =
    return $ map (,0) vars ++ env
  | otherwise = Left $ "patterns have duplicate variables: " ++ show vars

-- >>> extendPat [] (PtSingleVar "x")
-- Right [("x",0)]
-- >>> extendPat [("z", 1)] (PtMultiVar ["x", "y"])
-- Right [("x",0),("y",0),("z",1)]
-- >>> extendPat [] (PtMultiVar ["x", "x"])
-- Left "patterns have duplicate variables: [\"x\",\"x\"]"

-- Remove a pattern's leading bindings after checking their names and one use each.
dropPat :: LinearEnv -> Pattern -> Result LinearEnv
dropPat env PtUnit = return env
dropPat env (PtPair p q) = dropPat env (PtMultiVar (patternNames p ++ patternNames q))
dropPat ((x, used):tl) (PtSingleVar name)
  | x /= name = Left $ moduleName ++ "Result binder does not match its context: " ++ name
  | used == 1 = return tl
  | otherwise = Left $ moduleName ++ "Variable " ++ show name ++ " is not used"
dropPat env (PtMultiVar []) = return env
dropPat env (PtMultiVar (name:vars)) = do
  remaining <- dropPat env (PtSingleVar name)
  dropPat remaining (PtMultiVar vars)
dropPat env pat = Left $ moduleName ++ "Environment " ++ show env ++ " doesn't have enough variables for " ++ show pat ++ "!"

-- >>> dropPat [("x", 1), ("z", 0)] (PtSingleVar "x")
-- Right [("z",0)]
-- >>> dropPat [("x", 1), ("y", 1), ("z", 0)] (PtMultiVar ["x", "y"])
-- Right [("z",0)]
-- >>> dropPat [] (PtSingleVar "x")
-- Left "Linear Check: Environment [] doesn't have enough variables for x!"
