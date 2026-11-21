-- | Check that each recursive call in a fixpoint uses a strict subvalue
-- of its input pattern.

module Legacy.Recursion (checkFix) where

import Control.Monad (unless)
import Syntax

-- Prefix a structural-recursion refusal with its static-checking component.
moduleName :: String
moduleName = "Type Check: "

-- >>> moduleName
-- "Type Check: "

-- A recursive call has the declared base type and receives a strict input subvalue.
checkFix :: String -> BaseType -> BaseType -> IsoType -> Iso -> Result ()
checkFix name a b bodyTy body = do
  -- Read the final first-order result type through higher-order parameters.
  let terminal (ITyFun _ _ t) = terminal t
      terminal t = t
  unless (ITyBase a b == terminal bodyTy) $
    Left $ moduleName ++ "Fixpoint " ++ name ++ " has a different result type from its recursive calls"
  structuralFix name body

-- >>> checkFix "f" BTyUnit BTyUnit (ITyBase BTyUnit BTyUnit) (IsoValue [(ValUnit, ExpVal ValUnit)])
-- Right ()
-- >>> checkFix "f" BTyUnit BTyUnit (ITyBase BTyInt BTyInt) (IsoValue [])
-- Left "Type Check: Fixpoint f has a different result type from its recursive calls"

-- Check every recursive call, refusing higher-order uses whose decrease is unknown.
structuralFix :: String -> Iso -> Result ()
structuralFix name = iso where
  -- Inspect recursive uses inside annotated clauses and iso lambdas.
  iso (IsoAnn f _) = iso f
  iso (IsoLam x _ _ f) | x /= name = iso f
  iso (IsoValue clauses) = mapM_ (\(v, e) -> expression (properVariables False v) e) clauses
  iso f | not (mentions name f) = return ()
        | otherwise = refused
  -- Check one clause's calls against the variables known to be strict subvalues.
  expression _ (ExpVal _) = return ()
  expression smaller (ExpScale _ e) = expression smaller e
  expression smaller (ExpPlus es) = mapM_ (expression smaller) es
  expression smaller (ExpLet p f q e) = do
    if isSelf f
      then unless (argument q `elem` map Just smaller) refused
      else unless (not (mentions name f)) refused
    expression (filter (`notElem` patternNames p) smaller) e
  -- Recognize the recursive iso name through its type annotations.
  isSelf (IsoAnn f _) = isSelf f
  isSelf (IsoVar x) = x == name
  isSelf _ = False
  -- Read a recursive argument only when it is one named value.
  argument (PtSingleVar x) = Just x
  argument (PtMultiVar [x]) = Just x
  argument _ = Nothing
  refused = Left $ moduleName ++ "Recursive calls to " ++ name ++ " must use a strict input subvalue"

-- >>> let argument = PtSingleVar "x"
-- >>> let call = ExpLet (PtSingleVar "y") (IsoVar "f") argument (ExpVal (ValVar "y"))
-- >>> structuralFix "f" (IsoValue [(ValVar "x", call)])
-- Left "Type Check: Recursive calls to f must use a strict input subvalue"
-- >>> let tailArgument = PtSingleVar "n"
-- >>> let recurse = ExpLet (PtSingleVar "r") (IsoVar "f") tailArgument (ExpVal (ValSuc (ValVar "r")))
-- >>> structuralFix "f" (IsoValue [(ValSuc (ValVar "n"), recurse)])
-- Right ()

-- A variable under a data constructor denotes a smaller finite input value.
properVariables :: Bool -> Value -> [String]
properVariables smaller v = case v of
  ValVar x -> [x | smaller]
  ValSuc x -> properVariables True x
  ValCons x xs -> properVariables True x ++ properVariables True xs
  ValLInj x -> properVariables True x
  ValRInj x -> properVariables True x
  ValPair x y -> properVariables True x ++ properVariables True y
  ValAnn x _ -> properVariables smaller x
  _ -> []

-- >>> properVariables False (ValVar "x")
-- []
-- >>> properVariables False (ValPair (ValVar "x") (ValVar "y"))
-- ["x","y"]

-- Find free uses of a recursive iso name, respecting iso binders.
mentions :: String -> Iso -> Bool
mentions name f = case f of
  IsoVar x -> x == name
  IsoValue clauses -> any (expression . snd) clauses
  IsoLam x _ _ body -> x /= name && go body
  IsoFix x _ _ body -> x /= name && go body
  IsoApp x y -> go x || go y
  IsoSeq x y -> go x || go y
  IsoSum x y -> go x || go y
  IsoTensor x y -> go x || go y
  IsoDagger x -> go x
  IsoTrace x -> go x
  IsoAnn x _ -> go x
  where
    go = mentions name
    -- Find recursive-name mentions in local iso calls and their continuations.
    expression (ExpVal _) = False
    expression (ExpScale _ e) = expression e
    expression (ExpPlus es) = any expression es
    expression (ExpLet _ x _ e) = go x || expression e

-- >>> mentions "f" (IsoVar "f")
-- True
-- >>> mentions "f" (IsoLam "f" BTyUnit BTyUnit (IsoVar "f"))
-- False

