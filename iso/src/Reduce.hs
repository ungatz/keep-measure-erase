-- | Match type declarations with definitions before type checking.
-- A loop with an inferred type can stand on its own.

module Reduce (foldDefsPg) where

import Syntax
import qualified Data.List as L

-- Prefix refusals about incomplete declarations or references to later definitions.
moduleName :: String
moduleName = "Reduce: "

-- >>> moduleName
-- "Reduce: "

-- Pair types with definitions and check their source order, carrying the program along.
foldDefsPg :: (Declarations, Program) -> Result (Definitions, Program)
foldDefsPg (decls, pg) = do
  defs <- foldDefs decls
  earlierDefinitions [] decls
  return (defs, pg)

-- A definition may call earlier definitions and its own explicitly bound fixpoint.
earlierDefinitions :: [String] -> Declarations -> Result ()
earlierDefinitions _ [] = return ()
earlierDefinitions seen ((_, Left _):rest) = earlierDefinitions seen rest
earlierDefinitions seen ((name, Right iso):rest) = do
  case filter (`notElem` seen) (freeIsos [] iso) of
    [] -> earlierDefinitions (name:seen) rest
    missing:_ -> Left $ moduleName ++ name ++ " refers to " ++ missing ++ " before its definition"

-- Collect the iso names not bound by a lambda or an explicit fixpoint.
freeIsos :: [String] -> Iso -> [String]
freeIsos bound iso = case iso of
  IsoVar x -> [x | x `notElem` bound]
  IsoValue clauses -> concatMap (expression . snd) clauses
  IsoLam x _ _ body -> freeIsos (x:bound) body
  IsoFix x _ _ body -> freeIsos (x:bound) body
  IsoApp f g -> go f ++ go g
  IsoTrace body -> go body
  IsoSeq f g -> go f ++ go g
  IsoSum f g -> go f ++ go g
  IsoTensor f g -> go f ++ go g
  IsoDagger f -> go f
  IsoAnn body _ -> go body
  where
    go = freeIsos bound
    -- Include calls inside a local let before reading the rest of its expression.
    expression (ExpVal _) = []
    expression (ExpLet _ f _ e) = go f ++ expression e
    expression (ExpScale _ e) = expression e
    expression (ExpPlus es) = concatMap expression es

-- >>> foldDefsPg ([], PgTm TmUnit)
-- Right ([],unit)
-- >>> foldDefsPg ([("X", Right (IsoVar "Y"))], PgTm TmUnit)
-- Left "Reduce: X has no type declaration!"
-- >>> readFile "examples/loops/clauses/cycle.iso" >>= print . (\text -> FlatParser.parseDefsPg text >>= foldDefsPg)
-- Right ([("cycle",{left left unit <-> right left unit; right left unit <-> left right unit; left right unit <-> left left unit; right right unit <-> right right unit})],trace cycle)

-- Sort declarations by name so each type can be paired with its definition.
foldDefs :: Declarations -> Result [(String, Iso)]
foldDefs decls = foldDeclsAcc (L.sort decls) []

-- >>> foldDefs []
-- Right []
-- >>> let unitToUnit = ITyBase BTyUnit BTyUnit
-- >>> foldDefs [("X", Right (IsoValue [(ValUnit, ExpVal ValUnit)])), ("X", Left unitToUnit)]
-- Right [("X",{unit <-> unit})]
-- >>> foldDefs [("X", Right (IsoValue [(ValUnit, ExpVal ValUnit)]))]
-- Left "Reduce: X has no type declaration!"
-- >>> foldDefs [("X", Left unitToUnit)]
-- Left "Reduce: X has no definition!"
-- >>> foldDefs [("X", Left unitToUnit), ("X", Left unitToUnit)]
-- Left "Reduce: X has multiple type declarations!"
-- >>> foldDefs [("X", Left unitToUnit), ("X", Right (IsoVar "Y")), ("X", Right (IsoVar "Z"))]
-- Left "Reduce: X has multiple definitions!"
-- >>> let flipClauses = [(ValLInj ValUnit, ExpVal (ValRInj ValUnit)), (ValRInj ValUnit, ExpVal (ValLInj ValUnit))]
-- >>> foldDefs [("swapLoop", Right (IsoTrace (IsoValue flipClauses)))]
-- Right [("swapLoop",trace {left unit <-> right unit; right unit <-> left unit})]

-- Given a sorted list of declarations, return a list of possibly type
-- annotated isos.
foldDeclsAcc :: Declarations -> [(String, Iso)] -> Result [(String, Iso)]
foldDeclsAcc [] acc = return acc
foldDeclsAcc ((var, Left ty):decls) acc =
  case decls of
    ((var', Left _):_)
      | var' == var ->
        Left $ moduleName ++ var ++ " has multiple type declarations!"
    ((var', Right iso):decls')
      | var' == var && lookup var' decls' == Nothing ->
        foldDeclsAcc decls' ((var, (IsoAnn iso ty)):acc)
    ((var', Right _):_)
      | var' == var ->
        Left $ moduleName ++ var ++ " has multiple definitions!"
    ((var', _):_)
      | var' /= var ->
        Left $ moduleName ++ var ++ " has no definition!"
    _ -> Left $ moduleName ++ var ++ " has no definition!"
-- `var = loop { clauses }` has no declaration: its type is read off the clauses.
foldDeclsAcc ((var, Right iso@(IsoTrace (IsoValue _))):decls) acc
  | lookup var decls /= Nothing = Left $ moduleName ++ var ++ " has multiple definitions!"
  | otherwise = foldDeclsAcc decls ((var, iso):acc)
foldDeclsAcc ((var, Right _):_) _ =
  Left $ moduleName ++ var ++ " has no type declaration!"

-- >>> foldDeclsAcc [] [("X", IsoVar "Y")]
-- Right [("X",Y)]
-- >>> foldDeclsAcc [("X", Left unitToUnit), ("X", Right (IsoVar "Y"))] []
-- Right [("X",Y)]
-- >>> foldDeclsAcc [("X", Right (IsoVar "Y")), ("X", Left unitToUnit)] []
-- Left "Reduce: X has no type declaration!"
