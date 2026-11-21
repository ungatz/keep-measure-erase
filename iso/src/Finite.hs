-- | Check the finite, first-order programs accepted by @iso-exe@.
-- The parser and the REPL also accept the inherited recursive language.
-- Walk the typed definitions and the final term, iso or combinator to catch
-- uses of the recursive language. The shared interpreter then supplies the
-- requested value, type, matrix or loop result.
module Finite (check, typeOf, run, runTypedMat, runElim, runFloor) where

import qualified Run
import qualified FlatParser
import qualified Reduce
import qualified TypeCheck
import Syntax
import Data.Matrix (Matrix)
import qualified Data.Matrix

-- Refuse constructs belonging to the separate inherited language.
refuseLegacy :: String -> Result a
refuseLegacy feature = Left ("Finite source: " ++ feature ++ " belongs to the legacy language")

-- >>> refuseLegacy "lists" :: Result ()
-- Left "Finite source: lists belongs to the legacy language"

-- Retain only the finite first-order types of the paper.
checkBaseType :: BaseType -> Result ()
checkBaseType ty = if finiteType ty then return () else refuseLegacy (show ty)

-- >>> checkBaseType BTyZero
-- Right ()

-- A reversible source signature has finite input and output types.
checkSignature :: IsoType -> Result ()
checkSignature (ITyBase a b) = checkBaseType a >> checkBaseType b
checkSignature (ITyFun _ _ _) = refuseLegacy "higher-order iso parameters"

-- >>> checkSignature (ITyBase BTyUnit BTyUnit)
-- Right ()

-- Inspect every annotated value and each of its components.
checkValue :: Value -> Result ()
checkValue v = case v of
  ValAnn x ty -> checkBaseType ty >> checkValue x
  ValLInj x -> checkValue x
  ValRInj x -> checkValue x
  ValPair x y -> checkValue x >> checkValue y
  ValSuc _ -> refuseLegacy "natural-number recursion"
  ValEmpty -> refuseLegacy "lists"
  ValCons _ _ -> refuseLegacy "lists"
  _ -> return ()

-- >>> checkValue ValUnit
-- Right ()

-- Source isos use exactly the finite combinators in the paper's grammar.
checkIso :: Iso -> Result ()
checkIso f = case f of
  IsoValue clauses -> mapM_ (\(v, e) -> checkValue v >> checkExpression e) clauses
  IsoVar _ -> return ()
  IsoAnn g ty -> checkSignature ty >> checkIso g
  IsoSeq f1 f2 -> checkIso f1 >> checkIso f2
  IsoSum f1 f2 -> checkIso f1 >> checkIso f2
  IsoTensor f1 f2 -> checkIso f1 >> checkIso f2
  IsoDagger g -> checkIso g
  IsoTrace g -> checkIso g
  IsoFix {} -> refuseLegacy "recursive definitions"
  IsoLam {} -> refuseLegacy "higher-order iso parameters"
  IsoApp {} -> refuseLegacy "higher-order iso applications"

-- >>> checkIso (IsoTrace (IsoVar "R"))
-- Right ()

-- Check every local iso, including those occurring inside a scaled alternative.
checkExpression :: Exp -> Result ()
checkExpression (ExpVal v) = checkValue v
checkExpression (ExpLet _ f _ e) = checkIso f >> checkExpression e
checkExpression (ExpScale _ e) = checkExpression e
checkExpression (ExpPlus es) = mapM_ checkExpression es

-- >>> checkExpression (ExpPlus [])
-- Right ()

-- Inspect finite terms after the typechecker has resolved Qubit literals.
checkTerm :: Term -> Result ()
checkTerm tm = case tm of
  TmAnn t ty -> checkBaseType ty >> checkTerm t
  TmLInj t -> checkTerm t
  TmRInj t -> checkTerm t
  TmPair t u -> checkTerm t >> checkTerm u
  TmIsoApp f t -> checkIso f >> checkTerm t
  TmLet _ t u -> checkTerm t >> checkTerm u
  TmScale _ t -> checkTerm t
  TmPlus ts -> mapM_ checkTerm ts
  TmEmpty -> refuseLegacy "lists"
  TmCons _ _ -> refuseLegacy "lists"
  TmSuc _ -> refuseLegacy "natural-number recursion"
  _ -> return ()

-- >>> checkTerm TmUnit
-- Right ()

-- Both declared definitions and the final program belong to the same fragment.
checkFiniteProgram :: (Definitions, Program) -> Result (Definitions, Program)
checkFiniteProgram checked@(definitions, program) = do
  mapM_ (checkIso . snd) definitions
  case program of
    PgIs f -> checkIso f
    PgTm t -> checkTerm t
  return checked

-- >>> checkFiniteProgram ([], PgTm TmUnit)
-- Right ([],unit)

-- Infer source types before checking the finite fragment. Each execution
-- command then applies its usual checks for admitting a program.
checkFiniteSyntax :: String -> Result ()
checkFiniteSyntax source = do
  parsed <- FlatParser.parseDefsPg source
  definitionsAndProgram <- Reduce.foldDefsPg parsed
  typed <- TypeCheck.typeInferDefsPg definitionsAndProgram
  () <$ checkFiniteProgram typed

-- >>> checkFiniteSyntax "unit"
-- Right ()

-- Check types, exact variable use, coverage and numerical column admission.
check :: String -> Result (Definitions, Program)
check text = Run.check text >>= checkFiniteProgram

-- >>> check "unit"
-- Right ([],unit)

-- Evaluate a finite term or iso through the shared interpreter.
run :: String -> Result ProgramValue
run text = checkFiniteSyntax text >> Run.run text

-- >>> run "2 . unit"
-- Right 2.0 :+ 0.0 * unit

-- Return the type of a finite term or iso.
typeOf :: String -> Result ProgramType
typeOf text = checkFiniteSyntax text >> Run.typeOf text

-- >>> typeOf "unit"
-- Right (Left Unit)

-- Compute the matrix of a finite term or iso.
runTypedMat :: String -> Result (Matrix Scale)
runTypedMat text = checkFiniteSyntax text >> Run.runTypedMat text

-- >>> fmap (\m -> (Data.Matrix.nrows m, Data.Matrix.ncols m)) (runTypedMat "(zero :: 0)")
-- Right (0,1)

-- Explain the elimination steps of a finite feedback program.
runElim :: String -> Result String
runElim text = checkFiniteSyntax text >> Run.runElim text

-- >>> runElim "unit"
-- Left "Interpreter: elim expects a program of the form `trace ISO`, given unit"

-- Check all source definitions and execute the final combinator program.
runFloor :: String -> Result String
runFloor source = do
  (declarations, FloorProgram flow _) <- FlatParser.parseDefsFloor source
  -- The ordinary type checker expects a final term. Supplying unit lets it
  -- check the declarations before the combinator is checked below.
  definitionsAndUnit <- Reduce.foldDefsPg (declarations, PgTm TmUnit)
  typed <- TypeCheck.typeInferDefsPg definitionsAndUnit
  _ <- checkFiniteProgram typed
  checkCombinator flow
  Run.runFiniteFloor source

-- >>> fmap (const "ran") (runFloor "round R : Unit + Unit = {x <-> x} while R on unit")
-- Right "ran"

-- Allocation and hiding extend the finite language without adding recursive isos.
checkCombinator :: Flow -> Result ()
checkCombinator flow = case flow of
  FlBody _ -> refuseLegacy "explicit legacy loop-body lookup"
  FlSource g -> checkIso g
  FlSeq g h -> checkCombinator g >> checkCombinator h
  FlSum g h -> checkCombinator g >> checkCombinator h
  FlTensor g h -> checkCombinator g >> checkCombinator h
  FlTrace g -> checkCombinator g
  FlCount _ g -> checkCombinator g
  FlWhile g -> checkCombinator g
  FlArr g -> checkCombinator g
  FlLift g -> checkCombinator g
  FlHide g -> checkCombinator g
  FlDagger g -> checkCombinator g
  _ -> return ()

-- >>> checkCombinator (FlWhile (FlIso "R"))
-- Right ()
