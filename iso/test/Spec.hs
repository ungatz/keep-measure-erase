-- | Interpreter examples and refusals. A failing statement prints its name.

module Main (main) where

import Control.Monad (unless)
import Data.Either (isLeft, isRight)
import Data.List (isInfixOf)
import qualified Data.Matrix as M
import System.Exit (exitFailure)

import Convert (isUnitary, matrixizeScale, matrixizeEntangled, renderMatrix)
import Interp
import qualified Run
import qualified Finite
import Syntax
import TypeCheck

-- Report failed statements and one total.
main :: IO ()
main = do
  let checks = termChecks ++ isoChecks ++ admissionChecks ++ whileChecks ++ roundChecks
        ++ finiteColumnChecks ++ languageChecks ++ allocationChecks
      held = length (filter snd checks)
  mapM_ (\(name, _) -> putStrLn ("FAIL " ++ name)) (filter (not . snd) checks)
  putStrLn (show held ++ " / " ++ show (length checks) ++ " statements hold")
  unless (held == length checks) exitFailure

-- | A statement: its name, and whether the value prints as the given text.
prints :: Show a => String -> a -> String -> (String, Bool)
prints name value text = (name, show value == text)

-- | The environments of the term statements: x is unit; x is 4, over an older x that is unit;
-- only y is bound.
envX, envShadow, envNoX :: ValEnv
envX = ExtendBaseVEnv "x" [(1, PBValUnit)] (ExtendBaseVEnv "y" [(1, PBValInt 32)] EmptyVEnv)
envShadow = ExtendBaseVEnv "x" [(1, PBValInt 4)]
              (ExtendBaseVEnv "y" [(1, PBValInt 32)] (ExtendBaseVEnv "x" [(1, PBValUnit)] EmptyVEnv))
envNoX = ExtendBaseVEnv "y" [(1, PBValInt 32)] EmptyVEnv

-- | Terms: constants, variables, injections, a pair, and let with three kinds of pattern.
termChecks :: [(String, Bool)]
termChecks =
  [ prints "unit evaluates to unit" (interp (PgTm TmUnit)) "Right 1.0 :+ 0.0 * unit"
  , prints "32 evaluates to 32" (interp (PgTm (TmInt 32))) "Right 1.0 :+ 0.0 * 32"
  , prints "x is looked up in the environment" (interpEnv envX (PgTm x)) "Right 1.0 :+ 0.0 * unit"
  , prints "the nearer of two bindings of x is the one used" (interpEnv envShadow (PgTm x))
      "Right 1.0 :+ 0.0 * 4"
  , prints "an unbound x is refused" (interpEnv envNoX (PgTm x))
      "Left \"Interpreter: Cannot find the value x\""
  , prints "left x is refused when x is unbound" (interpEnv envNoX (PgTm leftX))
      "Left \"Interpreter: Cannot find the value x\""
  , prints "right 32 evaluates to right 32" (interpEnv envNoX (PgTm right32))
      "Right 1.0 :+ 0.0 * right 32"
  , prints "<left x, right 32> evaluates to <left unit, right 32>" (interpEnv envX (PgTm pair))
      "Right 1.0 :+ 0.0 * <left unit, right 32>"
  , prints "let <x, y> = <left x, right 32> in left x gives left left unit"
      (interpEnv envX (PgTm (TmLet (PtMultiVar ["x", "y"]) pair (TmLInj x))))
      "Right 1.0 :+ 0.0 * left left unit"
  , prints "let <x, y, z> = <left x, right 32> is refused: a pair has two components"
      (interpEnv envX (PgTm (TmLet (PtMultiVar ["x", "y", "z"]) pair (TmLInj x))))
      "Left \"Interpreter: Invalid pattern: no match for the value <left unit, right 32>\""
  , prints "let x = <left x, right 32> in x gives the pair"
      (interpEnv envX (PgTm (TmLet (PtSingleVar "x") pair x)))
      "Right 1.0 :+ 0.0 * <left unit, right 32>"
  ]
  where
    x = TmVar "x"
    leftX = TmLInj x
    right32 = TmRInj (TmInt 32)
    pair = TmPair leftX right32

-- | Isos: the reversal of the four values of 1 + (1 + (1 + 1)), as clauses on closed values, and
-- an iso with pattern variables that swaps the summands, applied and typed.
isoChecks :: [(String, Bool)]
isoChecks =
  [ prints "the reversal of four values evaluates to its clauses" (interpEnv envX (PgIs reversal))
      ("Right {left unit <-> right right right unit; right left unit <-> right right left unit; "
       ++ "right right left unit <-> right left unit; right right right unit <-> left unit}")
  , prints "the reversal sends left unit to right right right unit"
      (interp (PgTm (TmIsoApp reversal (TmLInj TmUnit))))
      "Right 1.0 :+ 0.0 * right right right unit"
  , prints "the swap of summands sends right right left unit to left right left unit" (interp (PgTm swapped))
      "Right 1.0 :+ 0.0 * left right left unit"
  , prints "the same application is well typed" (typeInfer (PgTm swapped))
      "Right ({left vl <-> right vl; right vr <-> left vr} right right left unit)"
  ]
  where
    four = [ValLInj ValUnit, ValRInj (ValLInj ValUnit), ValRInj (ValRInj (ValLInj ValUnit)),
            ValRInj (ValRInj (ValRInj ValUnit))]
    reversal = IsoValue (zip four (map ExpVal (reverse four)))
    left3 = BTySum BTyUnit (BTySum BTyUnit (BTySum BTyUnit BTyUnit))
    right3 = BTySum (BTySum BTyUnit (BTySum BTyUnit BTyUnit)) BTyUnit
    swapSummands =
      IsoValue [ (ValAnn (ValLInj (ValVar "vl")) left3, ExpVal (ValAnn (ValRInj (ValVar "vl")) right3))
               , (ValAnn (ValRInj (ValVar "vr")) left3, ExpVal (ValAnn (ValLInj (ValVar "vr")) right3)) ]
    swapped = TmIsoApp swapSummands (TmRInj (TmRInj (TmLInj TmUnit)))

-- | These statements are the examples: two different loop names are legal, a repeated name is refused,
-- phases preserve a variable-pattern iso, and multiplying its amplitudes by one half does not.
admissionChecks :: [(String, Bool)]
admissionChecks =
  [ prints "two undeclared loop definitions with the same name are refused"
      (Run.check (loopF ++ loopF ++ "f")) "Left \"Reduce: f has multiple definitions!\""
  , ("two independent undeclared loop definitions remain valid", isRight (Run.check (loopF ++ loopG ++ "f")))
  , ("singleton scale -1 is a valid phase", isRight (Run.check negativePhase))
  , ("singleton scale i is a valid phase", isRight (Run.check imaginaryPhase))
  , ("singleton scale 1/2 is refused", isLeft (Run.check halfScale))
  , ("variable-pattern underscaled Hadamard clauses are refused", isLeft (Run.check halfHadamard))
  , ("the identity matrix is unitary", isUnitary (M.identity 2))
  , ("the phases -1 and i form a unitary diagonal matrix", isUnitary (M.fromLists [[-1, 0], [0, 0 :+ 1]]))
  , ("the underscaled Hadamard matrix is refused", not (isUnitary (M.fromLists [[0.5, 0.5], [0.5, -0.5]])))
  ]
  where
    loopF = "f = loop { exit unit <-> exit unit; back unit <-> back unit } "
    loopG = "g = loop { exit unit <-> back unit; back unit <-> exit unit } "
    negativePhase = "F :: Qubit <-> Qubit F = { left x <-> -1 . left x; right x <-> -1 . right x } F"
    imaginaryPhase = "F :: Qubit <-> Qubit F = { left x <-> (0 :+ 1) . left x; right x <-> (0 :+ 1) . right x } F"
    halfScale = "F :: Qubit <-> Qubit F = { left x <-> 1/2 . left x; right x <-> 1/2 . right x } F"
    halfHadamard = "F :: Qubit <-> Qubit F = { left x <-> 1/2 . left x + 1/2 . right x; right x <-> 1/2 . left x - 1/2 . right x } F"

-- Each input is read by the same parser, typechecker and interpreter as "iso-exe run".
whileChecks :: [(String, Bool)]
whileChecks =
  [ ("different trip counts lose coherence", contains cycle3 ["[ 0.5 0 ]", "[ 0 0.5 ]"])
  , ("same trip count preserves coherence", contains stay ["[ 0.5 0.5 ]", "trace: 1"])
  , ("an unequal-payload measured rotation preserves coherence 3/5", contains
      (reference ++ "while bypassRound" ++ plus) ["[ 0.5 0.3 ]", "[ 0.3 0.5 ]"])
  , ("the coherent reference exits the difference port with certainty", contains
      (reference ++ "trace bypassRound ; H" ++ plus) ["output: 1 . 1", "squared norm: 1"])
  , ("the measured reference exits the difference port with probability 1/5", contains
      (reference ++ "while bypassRound ; H" ++ plus) ["[ 0.8 0 ]", "[ 0 0.2 ]"])
  , ("dropping a parity clock differs from measuring every return", contains
      (reference ++ "count 2 bypassRound ; discard ; H" ++ plus) ["[ 0.5 0 ]", "[ 0 0.5 ]"])
  , ("the loop-back type must match", isLeft (Run.runFloor wrongReturn))
  ]
  where
    plus = " on 0.7071067811865475 . 0 + 0.7071067811865475 . 1"
    cycle3 = "cycle3 :: (Qubit + Unit) <-> (Qubit + Unit) " ++
             "cycle3 = { left (left unit) <-> right unit; left (right unit) <-> left (left unit); " ++
             "right unit <-> left (right unit) } while cycle3" ++ plus
    stay = "stay :: (Qubit + Unit) <-> (Qubit + Unit) stay = { x <-> x } while stay" ++ plus
    reference = "round bypassRound : Qubit + Unit = { " ++
      "left (left unit) <-> left (left unit); " ++
      "left (right unit) <-> 3/5 . left (right unit) + 4/5 . right unit; " ++
      "right unit <-> -4/5 . left (right unit) + 3/5 . right unit } " ++
      "H :: Qubit <-> Qubit H = { " ++
      "0 <-> 0.7071067811865475 . 0 + 0.7071067811865475 . 1; " ++
      "1 <-> 0.7071067811865475 . 0 - 0.7071067811865475 . 1 } "
    wrongReturn = "bad :: (Unit + Qubit) <-> (Qubit + Unit) " ++
                  "bad = { left x <-> right x; right x <-> left x } while bad"
    contains program rows = case Run.runFloor program of
      Right output -> all (`isInfixOf` output) rows
      Left _ -> False

-- One declaration denotes the same ordinary iso through each loop constructor.
roundChecks :: [(String, Bool)]
roundChecks =
  [ ("trace, count, while, and the open round use the ordinary signature", all sameRun operations)
  , ("round remains a legal ordinary iso name", isRight (Run.check
      "round :: Unit <-> Unit round = {unit <-> unit} round"))
  , ("a round cannot shadow a flow operation", isLeft (Run.runFloor
      "round swap : Qubit + Unit = {x <-> x} trace swap"))
  , ("a completed trace is not a round clause table", isLeft (Run.runFloor
      ("big :: (Qubit + Qubit) <-> (Qubit + Qubit) big = {x <-> x} " ++
       "round s : Qubit = trace big count 2 s")))
  , ("non-sum, open, and infinite annotations are refused", all (isLeft . Run.runFloor)
      ["round s : Unit = {x <-> x} s", "round s : a + Unit = {x <-> x} s",
       "round s : Unit + [Unit] = {x <-> x} s"])
  , ("repeated names and invalid columns are refused", all (isLeft . Run.runFloor)
      [named ++ named ++ " trace s", "round s : Qubit = {x <-> 1/2 . x} s",
       "round s : Unit + Unit = {left unit <-> left unit; right unit <-> left unit} s"])
  , ("round clauses respect both annotated ends and cover the input", all (isLeft . Run.runFloor)
      ["round s : Qubit + Unit = {left unit <-> left unit; right unit <-> right unit} s",
       "round s : Qubit + Unit = {x <-> left x} s",
       "round s : Qubit + Unit = {left x <-> left x} s"])
  , ("nonlinear round patterns are refused", isLeft (Run.runFloor
      "round s : (Unit x Unit) + Unit = {left <x, x> <-> left <x, x>; right y <-> right y} s"))
  ]
  where
    named = "round s : Qubit + Unit = {x <-> x} "
    original = "s :: (Qubit + Unit) <-> (Qubit + Unit) s = {x <-> x} "
    operations = ["s", "trace s", "count 2 s", "while s"]
    sameRun op = let answer = Run.runFloor (original ++ op)
                 in isRight answer && Run.runFloor (named ++ op) == answer

-- Local gates and equal output terms contribute to the evaluated column.
finiteColumnChecks :: [(String, Bool)]
finiteColumnChecks =
  [ ("a phase inside one alternative cannot hide nonorthogonal columns", all (isLeft . Run.runFloor . (bad ++))
      ["b on exit unit", "trace b on unit", "count 2 b on unit", "while b on unit"])
  , ("the local-phase reflection has the actual orthogonal columns", case Run.runTypedMat (good ++ "b") of
      Right m -> m == M.fromLists [[0.6, 0.8], [0.8, -0.6]]
      Left _ -> False)
  , ("the local-phase reflection closes to one", contains (good ++ "trace b on unit") ["output: 1 . unit", "squared norm: 1"])
  , ("its parity clock returns the odd label", contains (good ++ "count 2 b; swap on unit") ["output: 1 . <1, unit>"])
  , ("its measured loop preserves total probability", contains (good ++ "while b on unit") ["[ 1 ]", "trace: 1"])
  , ("equal output coefficients are collected before admission", contains
      "f :: Unit <-> Unit f = {x <-> [1/2 . x + 1/2 . x]} f on unit" ["output: 1 . unit"])
  , ("nested sums with the identity column are admitted", isRight (Run.check
      "f :: Unit <-> Unit f = {x <-> [[1/2 . x + 1/2 . x] + 0 . x]} f"))
  , ("cancelling every amplitude is not a unitary column", isLeft (Run.check
      "f :: Unit <-> Unit f = {x <-> [x - x]} f"))
  , ("a nonunitary local iso cannot be cancelled by a later scale", isLeft (Run.check
      "f :: Unit <-> Unit f = {x <-> let y = {u <-> 2 . u} x in 1/2 . y} f"))
  , ("recursive local calls are refused before finite expansion", isLeft (Run.check
      "f :: Unit <-> Unit f = {x <-> let y = f x in y} f"))
  , ("term application also refuses a nonunitary anonymous iso", isLeft (Run.check
      "({0 :: Qubit <-> 0 :: Qubit; 1 <-> 0} 0)"))
  , prints "term application keeps a valid anonymous flip" (Run.run
      "({0 :: Qubit <-> 1 :: Qubit; 1 <-> 0} 0)") "Right 1.0 :+ 0.0 * right unit"
  , ("overflow cannot admit a nonfinite coefficient", isLeft (Run.check
      ("f :: Unit <-> Unit f = {unit <-> 0 . " ++ replicate 400 '9' ++ ".0 . unit} f")))
  , ("a higher-order result must pass the flow's evaluated matrix check", all (isLeft . Run.runFloor . (badApplication ++))
      ["b on exit unit", "trace b on unit", "count 2 b on unit", "while b on unit"])
  , ("a unitary higher-order result still runs", contains (goodApplication ++ "b on exit unit")
      ["output: 0.6 . 0  +  0.8 . 1", "squared norm: 1"])
  ]
  where
    unitPhase = "N :: Unit <-> Unit N = {unit <-> -1 . unit} "
    first = "round b : Unit + Unit = {exit x <-> [3/5 . exit x + 4/5 . back x]; "
    second sign = "back x <-> [" ++ sign ++ "4/5 . exit x + 3/5 . let y = N x in back y]} "
    bad = unitPhase ++ first ++ second "-"
    good = unitPhase ++ first ++ second ""
    makeApplication body = unitPhase ++
      "F :: (Unit <-> Unit) -> (Unit + Unit) <-> (Unit + Unit) " ++
      "F = \\h :: (Unit <-> Unit) -> " ++ body ++
      "b :: (Unit + Unit) <-> (Unit + Unit) b = [F N] "
    badApplication = makeApplication
      "{exit x <-> [3/5 . exit x + 4/5 . back x]; back x <-> [-4/5 . exit x + 3/5 . let y = h x in back y]} "
    goodApplication = makeApplication "{exit x <-> [3/5 . exit x + 4/5 . back x]; back x <-> [-4/5 . exit x + 3/5 . back x]} "
    contains program rows = case Run.runFloor program of
      Right output -> all (`isInfixOf` output) rows
      Left _ -> False

-- Allocation values must be closed and well typed even when no input can run.
allocationChecks :: [(String, Bool)]
allocationChecks =
  [ ("empty input does not bypass an allocation annotation", isLeft (empty "(unit :: Int)" "Unit"))
  , ("empty input does not bypass an unbound allocation value", isLeft (empty "x" "Unit"))
  , ("empty input does not bypass an invalid allocation index", isLeft (empty "1" "Unit"))
  , ("allocation cannot prepare a value of empty type", isLeft (empty "unit" "0"))
  , ("empty input does not bypass an unbound pair component", isLeft (empty "<unit, x>" "(Unit x Unit)"))
  , ("allocation of unit is valid on empty input", isRight (empty "unit" "Unit"))
  , ("an allocation annotation may name the correct factor", isRight (empty "(unit :: Unit)" "Unit"))
  , ("the only index of a one-value allocation is zero", isRight (empty "0" "Unit"))
  ]
  where
    -- An empty continuation fixes the allocated factor without providing an input.
    empty value factor = Finite.runFloor
      ("Z :: (0 x " ++ factor ++ ") <-> (0 x " ++ factor ++ ") Z = {} alloc " ++ value ++ "; Z")

-- The finite source grammar, its effects and the separated recursive boundary.
languageChecks :: [(String, Bool)]
languageChecks =
  [ ("sequence applies its left operand first", matrixIs (x ++ "F :: Qubit <-> Qubit F = X; X F") (M.identity 2))
  , ("sequence order is visible on noncommuting gates", matrixIs (x ++ phase ++ "X; P") (M.fromLists [[0,0 :+ 1],[1,0]]))
  , ("dagger conjugates a complex column", matrixIs (phase ++ "dagger P") (M.fromLists [[0 :+ (-1),0],[0,1]]))
  , ("direct sum preserves its two tagged blocks", matrixIs (x ++ phase ++ "X ⊕ P")
      (M.fromLists [[0,1,0,0],[1,0,0,0],[0,0,0 :+ 1,0],[0,0,0,1]]))
  , ("tensor uses pair basis order", matrixIs (x ++ phase ++ "X ⊗ P")
      (M.fromLists [[0,0,0 :+ 1,0],[0,0,0,1],[0 :+ 1,0,0,0],[0,1,0,0]]))
  , ("sequence works in a local call", matrixIs (x ++ "F :: Qubit <-> Qubit F = {a <-> let b = (X; X) a in b} F") (M.identity 2))
  , ("a variable pattern at empty type covers no inputs", dimensions "Z :: 0 <-> 0 Z = {x <-> x} Z" 0 0)
  , ("input annotations are checked against the input type", isLeft (Finite.runFloor "I :: Unit <-> Unit I = {unit <-> unit} I on (unit :: 0)"))
  , ("allocation annotations are checked against their factor", isLeft (Finite.runFloor "P :: (Unit x Unit) <-> (Unit x Unit) P = {x <-> x} alloc (unit :: Int); P on unit"))
  , ("count does not reopen a closed source name", isLeft (Finite.runFloor "round R : Unit + Unit = {exit unit <-> back unit; back unit <-> exit unit} C :: Unit <-> Unit C = trace R count 2 C"))
  , ("an empty iso has zero rows and columns", dimensions "Z :: 0 <-> 0 Z = {} Z" 0 0)
  , ("a zero vector at empty type has zero rows and one column", dimensions "(zero :: 0)" 0 1)
  , ("an empty matrix printer retains both dimensions", renderMatrix (M.zero 0 1 :: M.Matrix Scale) == "empty matrix 0 x 1")
  , ("mathematical scalar terms are not normalized implicitly", matrixIs "2 . unit" (M.fromLists [[2]]))
  , ("an iso sends the zero vector to zero", show (Finite.run "I :: Unit <-> Unit I = {unit <-> unit} (I (zero :: Unit))") == "Right zero")
  , ("equal output terms add in raw matrix columns", matrixizeScale [[(0.25,'a'),(0.75,'a')]] ['a'] == M.fromLists [[1]])
  , ("equal output terms add in raw state columns", matrixizeEntangled [(0.25,'a'),(0.75,'a')] ['a'] == M.fromLists [[1]])
  , ("unused input variables are refused", isLeft (Finite.check "F :: Unit <-> Unit F = {x <-> unit} F"))
  , ("sum alternatives use the same context", isLeft (Finite.check "F :: Unit <-> Unit F = {x <-> [1/2 . x + 1/2 . unit]} F"))
  , ("definitions cannot refer forward", isLeft (Finite.check "F :: Unit <-> Unit F = G G :: Unit <-> Unit G = {unit <-> unit} F"))
  , ("the paper frontend excludes integers", isLeft (Finite.run "32"))
  , ("the paper frontend excludes recursive definitions", isLeft (Finite.run "fix f :: (Unit <-> Unit) -> {unit <-> unit}"))
  , ("count requires a reversible body", isLeft (Finite.runFloor (roundR ++ "count 2 (arr R)")))
  , ("while requires a reversible body", isLeft (Finite.runFloor (roundR ++ "while (arr R)")))
  , ("source trace excludes channel feedback", isLeft (Finite.runFloor (roundR ++ "trace (arr (arr R))")))
  , ("arr embeds an isometry as a channel", contains (x ++ "arr (arr X) on 0") ["type: Qubit ~> Qubit", "[ 0 0 ]", "[ 0 1 ]"])
  , ("lift retains the selected input columns", contains (rotation ++ "lift U on unit") ["type: Unit >-> Qubit", "0.6 . 0", "0.8 . 1"])
  , ("hiding sums equal hidden indices", contains (bell ++ "hide (lift B) on unit") ["[ 0.36 0 ]", "[ 0 0.64 ]"])
  , ("a hidden type must be inhabited", isLeft (Finite.runFloor "U :: (0 + 0) <-> (Unit x 0) U = {} hide (lift U)"))
  ]
  where
    x = "X :: Qubit <-> Qubit X = {0 <-> 1; 1 <-> 0} "
    phase = "P :: Qubit <-> Qubit P = {0 <-> (0 :+ 1) . 0; 1 <-> 1} "
    roundR = "round R : Unit + Unit = {x <-> x} "
    rotation = "U :: (Unit + Unit) <-> Qubit U = {exit unit <-> [3/5 . 0 + 4/5 . 1]; back unit <-> [-4/5 . 0 + 3/5 . 1]} "
    bell = "B :: (Unit + (Unit + Qubit)) <-> (Qubit x Qubit) B = {left unit <-> [3/5 . <0, 0> + 4/5 . <1, 1>]; right (left unit) <-> <0, 1>; right (right 0) <-> <1, 0>; right (right 1) <-> [4/5 . <0, 0> - 3/5 . <1, 1>]} "
    matrixIs source expected = case Finite.runTypedMat source of
      Right actual -> actual == expected
      Left _ -> False
    dimensions source rows cols = case Finite.runTypedMat source of
      Right actual -> M.nrows actual == rows && M.ncols actual == cols
      Left _ -> False
    contains source fragments = case Finite.runFloor source of
      Right actual -> all (`isInfixOf` actual) fragments
      Left _ -> False
