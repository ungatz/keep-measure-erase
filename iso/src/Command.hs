-- | Run commands from a file or from the interactive prompt.
-- Answers go to the supplied handle and errors go to stderr.

module Command
  ( eval, evalFile, evalToMatrix, evalToMatrixFile
  , elim, elimFile, runFloor, runFloorFile, typeOf, typeOfFile
  ) where

import Control.Exception
import Control.Monad.IO.Class
import Data.Char
import qualified Data.List as List
import qualified Finite as Run
import Convert (renderMatrix)
import Syntax (Result)
import System.IO

-- Commands
-- Load a file and convert it to matrix.
evalToMatrixFile :: Handle -> String -> IO ()
evalToMatrixFile = loadF evalToMatrix

-- >>> evalToMatrixFile stdout "examples/loops/clauses/cycle.iso"
-- ┌                       ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 │
-- └                       ┘

-- Read a string and convert it to matrix.
evalToMatrix :: Handle -> String -> IO ()
evalToMatrix _ "" = return ()
evalToMatrix hdl source = case Run.runTypedMat (trim source) of
  Right matrix -> hPutStrLn hdl (renderMatrix matrix)
  Left reason -> hPutStrLn stderr reason

-- >>> evalToMatrix stdout "unit"
-- ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> evalToMatrix stdout "{x :: Unit <-> x}"
-- ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘

-- Load a file and print the loop elimination of its `trace ISO` program.
elimFile :: Handle -> String -> IO ()
elimFile = loadF elim

-- >>> elimFile stdout "examples/loops/clauses/cycle.iso"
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

-- Read a string and print the loop elimination of its `trace ISO` program.
elim :: Handle -> String -> IO ()
elim _ "" = hPutStr stderr ""
elim hdl input = case Run.runElim input of
  Right transcript -> hPutStr hdl transcript
  Left err -> hPutStrLn stderr err

-- >>> elim stdout "trace {left unit <-> right unit; right unit <-> left unit}"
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

-- Read a combinator program from a file and print its results.
runFloorFile :: Handle -> String -> IO ()
runFloorFile = loadF runFloor

-- >>> runFloorFile stdout "examples/with-reference-while.iso"
-- term: while bypassRound
-- core: trace (bypassRound ; alloc 0 ; dist ; id + (id * (succ 2)) ; factor ; discard)
-- type: Qubit ~> Qubit
-- on 0.6 . 0 + 0.8 . 1:
--   density matrix, rows and columns 0 1:
--   [ 0.36 0.288 ]
--   [ 0.288 0.64 ]
--   trace: 1

-- Evaluate a combinator program and print its vector or density-matrix results.
runFloor :: Handle -> String -> IO ()
runFloor _ "" = hPutStr stderr ""
runFloor hdl input = case Run.runFloor input of
  Right out -> hPutStr hdl out
  Left err -> hPutStrLn stderr err

-- >>> runFloor stdout "X :: Qubit <-> Qubit X = { 0 <-> 1; 1 <-> 0 } X on 0"
-- term: X
-- core: X
-- type: Qubit <-> Qubit
-- on 0:
--   output: 1 . 1
--   squared norm: 1

-- Load a string and evaluate its value.
eval :: Handle -> String -> IO ()
eval hdl input = parseOneLine hdl $ trim input

-- >>> eval stdout "unit"
-- 1.0 :+ 0.0 * unit
-- >>> eval stdout "  (left unit :: Unit + Unit)  "
-- 1.0 :+ 0.0 * left unit

-- Load a file and evaluate its value.
evalFile :: Handle -> String -> IO ()
evalFile = loadF parseOneLine

-- >>> evalFile stdout "examples/loops/clauses/rus.iso"
-- {left unit <-> ((1.0 :+ 0.0) * right unit); right unit <-> ((1.0 :+ 0.0) * left unit)}

-- Read a program from a file and print its inferred type.
typeOfFile :: Handle -> String -> IO ()
typeOfFile = loadF typeOf

-- >>> typeOfFile stdout "examples/loops/clauses/flip.iso"
-- (Unit + Unit) <-> (Unit + Unit)

-- Check program text and print its term or iso type.
typeOf :: Handle -> String -> IO ()
typeOf _ "" = hPutStr stderr ""
typeOf hdl parseThis = case Run.typeOf $ trim parseThis of
  Right (Left ty) -> hPrint hdl ty
  Right (Right ty) -> hPrint hdl ty
  Left err -> hPutStrLn stderr err

-- >>> typeOf stdout "unit"
-- Unit
-- >>> typeOf stdout "{x :: Qubit <-> x}"
-- (Unit + Unit) <-> (Unit + Unit)

-- Helper functions
-- Remove leading and trailing whitespace from text or a file name.
trim :: String -> String
trim = List.dropWhileEnd isSpace . List.dropWhile isSpace

-- >>> trim "  unit \n"
-- "unit"

-- Read the file completely, using empty text after a warning if acquisition fails.
loadFile :: String -> IO String
loadFile file =
  catch (do text <- readFile file
            _ <- evaluate (length text)
            return text)
  (\e -> do let err = show (e :: IOException)
            hPutStrLn stderr ("Warning:" ++ err)
            return "")

-- >>> loadFile "examples/symmetric/unit.iso"
-- "unit\n"
-- >>> loadFile "no-such-file.iso"
-- ""
-- stderr-prefix: Warning:no-such-file.iso:

-- Read the named file and pass its text and the output handle to a command.
loadF :: (Handle -> String -> IO ()) -> Handle -> String -> IO ()
loadF f hdl cmdStr =
  let str = trim cmdStr in
  if str == ""
  then liftIO $ putStrLn "File name required!"
  else do
    input <- liftIO $ loadFile $ trim str
    f hdl input

-- >>> loadF (\h s -> hPutStrLn h (show (length s))) stdout "examples/symmetric/unit.iso"
-- 5
-- >>> loadF (\h s -> hPutStrLn h s) stdout "   "
-- File name required!

-- Evaluate program text and print the resulting value or a refusal.
parseOneLine :: Handle -> String -> IO ()
parseOneLine = procOneLine Run.run

-- >>> parseOneLine stdout "unit"
-- 1.0 :+ 0.0 * unit

-- For nonempty text, print the command's result to the handle or its error to stderr.
procOneLine :: Show a => (String -> Result a) -> Handle -> String -> IO ()
procOneLine _ _ "" = hPutStr stderr ""
procOneLine f hdl parseThis = case f parseThis of
  Right val -> hPrint hdl $ val
  Left err -> hPutStrLn stderr err

-- >>> procOneLine (\s -> Right (length s) :: Result Int) stdout "unit"
-- 4
