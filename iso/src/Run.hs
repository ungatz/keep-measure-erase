-- | Parse and check a program, then compute the result requested by the command.

module Run (check, typeOf, run, runTypedMat, runElim, runFloor, runFiniteFloor) where

import Convert
import Expand
import qualified Data.Complex as C
import qualified Floor
import FlatParser
import Data.Matrix as M
import qualified Data.List as List
import Interp
import LinearCheck
import OrthoCheck
import Reduce
import Syntax as S
import TypeCheck

-- Prefix refusals from the command's evaluation and matrix-conversion passes.
moduleName :: String
moduleName = "Run: "

-- >>> moduleName
-- "Run: "

-- Parse and check source text, returning the annotated definitions and final program.
check :: String -> S.Result (Definitions, Program)
check str =
  Right str >>=
  parseDefsPg >>=
  foldDefsPg >>=
  typeInferDefsPg >>=
  linearCheckDefsPg >>=
  odCheck

-- >>> check "unit"
-- Right ([],unit)
-- >>> check "left unit"
-- Left "Type Check: Type annotation is required for the term left unit"
-- >>> check "(left unit :: Unit + Unit)"
-- Right ([],left unit)
-- >>> readFile "examples/loops/clauses/flip.iso" >>= print . fmap snd . check
-- Right trace flipBody
-- >>> readFile "examples/refusals/clauses/shape.iso" >>= print . fmap snd . check
-- Left "Type Check: trace: expect an iso of type (a + c) <-> (b + c), got Unit <-> Unit"
-- >>> readFile "examples/refusals/clauses/mismatch.iso" >>= print . fmap snd . check
-- Left "Type Check: trace: the loop-back summands differ: Unit, (Unit + Unit)"

-- Check a source program and evaluate it in the environment of its definitions.
run :: String -> S.Result ProgramValue
run str = Right str >>= check >>= interpDefsPg

-- >>> run "unit"
-- Right 1.0 :+ 0.0 * unit
-- >>> run "{x :: Unit <-> x}"
-- Right {x <-> x}
-- >>> run "X :: Qubit <-> Qubit X = { 0 <-> 1; 1 <-> 0 } (X 0)"
-- Right 1.0 :+ 0.0 * right unit
-- >>> readFile "examples/loops/clauses/undo.iso" >>= print . run
-- Right {left unit <-> ((1.0000000000760982 :+ 0.0) * left unit); right unit <-> ((1.0000000000760982 :+ 0.0) * right unit)}

-- Return the checked program's base type or iso type.
typeOf :: String -> S.Result ProgramType
typeOf str = do
  (_, pg) <- check str
  annotatedType pg

-- >>> typeOf "unit"
-- Right (Left Unit)
-- >>> typeOf "{x :: Unit <-> x}"
-- Right (Right Unit <-> Unit)
-- >>> readFile "examples/loops/clauses/flip.iso" >>= print . typeOf
-- Right (Right (Unit + Unit) <-> (Unit + Unit))

-- The transcript of the loop elimination of a program `trace ISO`.
runElim :: String -> S.Result String
runElim str = Right str >>= check >>= elimDefsPg

-- >>> runElim "unit"
-- Left "Interpreter: elim expects a program of the form `trace ISO`, given unit"
-- >>> readFile "examples/loops/clauses/undo.iso" >>= either putStrLn putStr . runElim
-- clause table before elimination:
--   exit 0 -> 0.5 . exit 0 - 0.5 . exit 1 + 0.5 . back 0 - 0.5 . back 1
--   exit 1 -> 0.5 . exit 0 + 0.5 . exit 1 + 0.5 . back 0 + 0.5 . back 1
--   back 0 -> -0.5 . exit 0 + 0.5 . exit 1 + 0.5 . back 0 - 0.5 . back 1
--   back 1 -> -0.5 . exit 0 - 0.5 . exit 1 + 0.5 . back 0 + 0.5 . back 1
-- step 1 of 2: eliminate back 0
--   self-loop d = 0.5
--   factor 1/(1-d) = 2
--   remaining clause system:
--     exit 0 -> -0.0000000000380491 . exit 0 + 0.0000000000380491 . exit 1 - 1 . back 1
--     exit 1 -> -0.0000000000380491 . exit 0 + 1 . exit 1 - 0.0000000000380491 . back 1
--     back 1 -> -1 . exit 0 + 0.0000000000380491 . exit 1 - 0.0000000000380491 . back 1
-- step 2 of 2: eliminate back 1
--   self-loop d = -0.0000000000380491
--   factor 1/(1-d) = 1
--   remaining clause system:
--     exit 0 -> 1 . exit 0
--     exit 1 -> 1 . exit 1
-- final clause iso:
--   0 <-> 1 . 0
--   1 <-> 1 . 1

-- Run the definitions and final combinator program (see Floor).
runFloor :: String -> S.Result String
runFloor = runFloorWith True

-- In the paper language, a name denotes its declared map even inside count or while.
runFiniteFloor :: String -> S.Result String
runFiniteFloor = runFloorWith False

-- The flag lets a named closed loop be reopened as a body, which the paper language refuses.
runFloorWith :: Bool -> String -> S.Result String
runFloorWith legacyBodies str = do
  (decls, fp) <- parseDefsFloor str
  _ <- foldDefsPg (decls, PgTm TmUnit) >>= typeInferDefsPg >>= linearCheckDefsPg >>= odCheck
  let lookupMatrix wantBody iso
        | wantBody && not legacyBodies = Left "Run: a finite source name denotes its declared iso"
        | otherwise = isoMatrixOf decls wantBody iso
  if legacyBodies then Floor.runLegacyFloor lookupMatrix fp else Floor.runFloor lookupMatrix fp

-- >>> runFloor ""
-- Left "Invalid input!"
-- >>> either putStrLn putStr (runFloor "X :: Qubit <-> Qubit X = { 0 <-> 1; 1 <-> 0 } X on 0")
-- term: X
-- core: X
-- type: Qubit <-> Qubit
-- on 0:
--   output: 1 . 1
--   squared norm: 1
-- >>> readFile "examples/with-reference-while.iso" >>= either putStrLn putStr . runFloor
-- term: while bypassRound
-- core: trace (bypassRound ; alloc 0 ; dist ; id + (id * (succ 2)) ; factor ; discard)
-- type: Qubit ~> Qubit
-- on 0.6 . 0 + 0.8 . 1:
--   density matrix, rows and columns 0 1:
--   [ 0.36 0.288 ]
--   [ 0.288 0.64 ]
--   trace: 1

-- Obtain a checked named-iso matrix, selecting its loop body when wantBody is True.
isoMatrixOf :: Declarations -> Bool -> Iso -> S.Result (BaseType, BaseType, M.Matrix (C.Complex Double))
isoMatrixOf decls wantBody iso = do
  (defs, pg) <- foldDefsPg (decls, PgIs iso) >>= typeInferDefsPg >>= linearCheckDefsPg >>= odCheck
  target <- if wantBody then loopBodyPg defs else return pg
  ty <- annotatedType target
  val <- interpDefsPg (defs, target)
  mat <- matrixizeTypedIso ty val
  case ty of
    Right (ITyBase a b) -> do
      na <- length <$> expandType a
      if ncols mat /= na
        then Left $ moduleName ++ name ++ " is not defined on every closed value of " ++ show a
        else if isUnitaryWithin 1e-9 mat
          then return (a, b, fmap toComplex mat)
          else Left $ moduleName ++ name ++ " evaluated to a nonunitary matrix"
    _ -> Left $ moduleName ++ name ++ " is not an iso between base types"
  where
    name = show iso
    -- Find the named loop's body and present it as a program for evaluation.
    loopBodyPg defs = case lookup name defs >>= loopBodyOf of
      Just inner -> return (PgIs inner)
      Nothing -> Left $ moduleName ++ name ++ " is not defined as a loop, so it has no body"

-- >>> isoMatrixOf [] False (IsoVar "X")
-- Left "Type Check: Cannot find the iso variable \"X\""
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> let qubitToQubit = ITyBase qubit qubit
-- >>> let flipLiterals = [(ValInt 0, ExpVal (ValInt 1)), (ValInt 1, ExpVal (ValInt 0))]
-- >>> isoMatrixOf [("X", Left qubitToQubit), ("X", Right (IsoValue flipLiterals))] False (IsoVar "X")
-- Right ((Unit + Unit),(Unit + Unit),┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘)
-- >>> isoMatrixOf [("X", Left qubitToQubit), ("X", Right (IsoValue flipLiterals))] True (IsoVar "X")
-- Left "Run: X is not defined as a loop, so it has no body"

-- Find a trace body through surrounding annotations, returning Nothing for other isos.
loopBodyOf :: Iso -> Maybe Iso
loopBodyOf (IsoTrace inner) = Just inner
loopBodyOf (IsoAnn iso _) = loopBodyOf iso
loopBodyOf _ = Nothing

-- >>> loopBodyOf (IsoVar "X")
-- Nothing
-- >>> let unitToUnit = ITyBase BTyUnit BTyUnit
-- >>> loopBodyOf (IsoAnn (IsoTrace (IsoVar "B")) unitToUnit)
-- Just B

-- Check and evaluate a program, then construct the finite matrix of its result.
runTypedMat :: String -> S.Result (M.Matrix Scale)
runTypedMat str = do
  (defs, pg) <- check str
  val <- interpDefsPg (defs, pg)
  matrixizePg pg val

-- >>> runTypedMat "unit"
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> runTypedMat "{x :: Unit <-> x}"
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> readFile "examples/loops/clauses/cycle.iso" >>= print . runTypedMat
-- Right ┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘

-- Use finite type annotations to form the matrix of a value or first-order iso.
matrixizeTypedIso :: ProgramType -> ProgramValue -> S.Result (Matrix Scale)
matrixizeTypedIso (Right (ITyBase lTy rTy)) (PI (PIValBase pairs env)) = do
  lhs <- expandType lTy
  rhs <- expandType rTy
  pairs' <- applyToPairs (PIValBase pairs env) lhs
  let rhs' = map snd pairs'
  return $ matrixizeScale rhs' rhs
matrixizeTypedIso (Left ty) (PB val) = do
  vals <- expandType ty
  return $ matrixize (List.sort vals) val
matrixizeTypedIso (Left ty) (PQ vals) = do
  allVals <- expandType ty
  return $ matrixizeEntangled vals allVals
matrixizeTypedIso (Right ty) (PI val) = Left $ moduleName ++ "Cannot convert an iso lambda to matrix: " ++
  show val ++ "::" ++ show ty
matrixizeTypedIso ty val = Left $ moduleName ++ "Type and value mismatch: " ++ show val ++ ", " ++ show ty

-- >>> let one = PBValRight PBValUnit
-- >>> matrixizeTypedIso (Left qubit) (PB one)
-- Right ┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> let zero = PBValLeft PBValUnit
-- >>> matrixizeTypedIso (Left qubit) (PQ [(0.6, zero), (0.8, one)])
-- Right ┌            ┐
-- │ 0.6 :+ 0.0 │
-- │ 0.8 :+ 0.0 │
-- └            ┘
-- >>> let flipValue = PIValBase [(zero, ExpVal (ValRInj ValUnit)), (one, ExpVal (ValLInj ValUnit))] EmptyVEnv
-- >>> matrixizeTypedIso (Right qubitToQubit) (PI flipValue)
-- Right ┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘
-- >>> matrixizeTypedIso (Left BTyUnit) (PI (PIValLam "f" (IsoVar "f") EmptyVEnv))
-- Left "Run: Type and value mismatch: \\f -> f, Left Unit"

-- Apply the iso to every basis input, propagating a failed column.
applyToPairs :: ProgramIsoValue -> [ProgramBaseValue] -> S.Result [(ProgramBaseValue , EntangledValue)]
applyToPairs _ [] = return []
applyToPairs iso (l:ls) =
  case applyIso iso [(1, l)] of
    Right r -> do
      pairs <- applyToPairs iso ls
      return ((l,r): pairs)
    Left reason -> Left reason

-- >>> applyToPairs (PIValBase [] EmptyVEnv) []
-- Right []
-- >>> applyToPairs (PIValBase [(zero, ExpVal (ValRInj ValUnit))] EmptyVEnv) [zero, one]
-- Left "Interpreter: Invalid pattern: no match for the value right unit"

-- Read a program's type annotation and use it to construct the result's matrix.
matrixizePg :: Program -> ProgramValue -> S.Result (Matrix Scale)
matrixizePg pg val = do
  ty <- annotatedType pg
  matrixizeTypedIso ty val

-- >>> matrixizePg (PgTm (TmAnn TmUnit BTyUnit)) (PB PBValUnit)
-- Right ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> matrixizePg (PgTm TmUnit) (PB PBValUnit)
-- Left "The given program unit is not type annotated!"

-- Read the program's outer type annotation, refusing a program without one.
annotatedType :: Program -> S.Result ProgramType
annotatedType (PgTm (TmAnn _ ty)) = return $ Left ty
annotatedType (PgIs (IsoAnn _ ty)) = return $ Right ty
annotatedType pg = Left $ "The given program " ++ show pg ++ " is not type annotated!"

-- >>> annotatedType (PgTm (TmAnn TmUnit BTyUnit))
-- Right (Left Unit)
-- >>> annotatedType (PgIs (IsoAnn (IsoVar "X") unitToUnit))
-- Right (Right Unit <-> Unit)
-- >>> annotatedType (PgIs (IsoVar "X"))
-- Left "The given program X is not type annotated!"
