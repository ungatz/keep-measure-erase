{-# LANGUAGE DeriveDataTypeable, RecordWildCards #-}
-- cmdargs annotations must be evaluated separately for each command.
-- https://github.com/ndmitchell/cmdargs#readme
{-# OPTIONS_GHC -fno-cse #-}

-- | Run a finite iso program from a file or open the interactive interpreter.
-- File commands print their answer to stdout unless given @--output FILE@.
-- A refused program reports its error on stderr and exits with a failing
-- status. The interactive interpreter can accept another command after an error.
module Main (main) where

import Control.Exception (evaluate)
import qualified Finite
import qualified Repl
import Convert (renderMatrix)
import Syntax (Result)
import System.Console.CmdArgs
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)
import System.IO.Error (catchIOError)

-- File commands take a source path and an optional output path.
-- impossible: runCommand reads these fields only on a file command.
data IsoMode = Repl
  | Eval {input :: FilePath, output :: FilePath}
  | Matrix {input :: FilePath, output :: FilePath}
  | Elim {input :: FilePath, output :: FilePath}
  | Run {input :: FilePath, output :: FilePath}
  | Type {input :: FilePath, output :: FilePath}
  deriving (Data, Typeable, Show, Eq)

-- Open the REPL by default.
repl :: IsoMode
repl = Repl &= help "Start the interactive interpreter (default)"

-- Evaluate a term or clause table.
evalFile :: IsoMode
evalFile = Eval {
  input = def &= argPos 0 &= typ "FILE",
  output = def &= help "Write the answer to FILE" &= typ "FILE"
  } &= help "Evaluate a program"

-- Print the matrix of a term or clause table.
matrixFile :: IsoMode
matrixFile = Matrix {
  input = def &= argPos 0 &= typ "FILE",
  output = def &= help "Write the answer to FILE" &= typ "FILE"
  } &= help "Print the matrix of a program"

-- Show how closing a trace removes each returning basis value.
elimFile :: IsoMode
elimFile = Elim {
  input = def &= argPos 0 &= typ "FILE",
  output = def &= help "Write the answer to FILE" &= typ "FILE"
  } &= help "Show clause elimination for trace ISO"

-- Apply a combinator program to its input state.
runFile :: IsoMode
runFile = Run {
  input = def &= argPos 0 &= typ "FILE",
  output = def &= help "Write the answer to FILE" &= typ "FILE"
  } &= help "Run a combinator program with trace, count, while, alloc or discard"

-- Print the inferred type of a term or clause table.
typeFile :: IsoMode
typeFile = Type {
  input = def &= argPos 0 &= typ "FILE",
  output = def &= help "Write the answer to FILE" &= typ "FILE"
  } &= help "Print the inferred type"

-- Parse a command name and its file arguments.
commandLine :: Mode (CmdArgs IsoMode)
commandLine = cmdArgsMode $ modes [repl &= auto, evalFile, matrixFile, elimFile, runFile, typeFile]
  &= help "Finite reversible programs and quantum loop interpretations"
  &= program "iso"
  &= summary "iso 0.1.0.0"

-- Run the selected command and report file-access errors.
main :: IO ()
main = catchIOError (cmdArgsRun commandLine >>= runCommand) fileError

-- Print a file-access error and finish with a failing exit status.
fileError :: IOError -> IO ()
fileError err = hPutStrLn stderr (show err) >> exitFailure

-- Each file command enters through the finite-language checker.
runCommand :: IsoMode -> IO ()
runCommand Repl = Repl.repl
runCommand Eval{..} = runFileCommand (fmap showLine . Finite.run) input output
runCommand Matrix{..} = runFileCommand (fmap ((++ "\n") . renderMatrix) . Finite.runTypedMat) input output
runCommand Elim{..} = runFileCommand Finite.runElim input output
runCommand Run{..} = runFileCommand Finite.runFloor input output
runCommand Type{..} = runFileCommand (fmap (either showLine showLine) . Finite.typeOf) input output

-- Format a value for one line of command output.
showLine :: Show a => a -> String
showLine value = show value ++ "\n"

-- Read and evaluate before writing so the input and output can share a path.
-- A refused program leaves the contents of an existing output file intact.
runFileCommand :: (String -> Result String) -> FilePath -> FilePath -> IO ()
runFileCommand command sourceFile outputFile = do
  source <- readFile sourceFile
  _ <- evaluate (length source)
  case command source of
    Left err -> hPutStrLn stderr err >> exitFailure
    Right answer -> do
      _ <- evaluate (length answer)
      if null outputFile then putStr answer else writeFile outputFile answer
