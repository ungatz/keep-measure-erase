-- | Evaluate a program or a colon command at the interactive prompt.

module Repl
  ( repl
  ) where

import qualified Command as Cmd
import Control.Monad.IO.Class
import Data.List (groupBy, sortBy, isPrefixOf)
import System.Console.Repline as Repline hiding (banner)
import System.Exit
import System.IO

type Repl a = HaskelineT IO a

data CmdKind =
  General
  deriving (Eq, Ord, Show)

-- >>> [General]
-- [General]

data CmdHelp = CmdHelp {
  cmd :: String,
  short :: String,
  args :: [String],
  kind :: CmdKind,
  help :: String

-- >>> CmdHelp ":quit" ":q" [] General "Quit the program."
-- CmdHelp {cmd = ":quit", short = ":q", args = [], kind = General, help = "Quit the program."}

} deriving (Eq, Ord, Show)

-- Select the ordinary prompt or the continuation prompt for a multiline entry.
banner :: MultiLine -> Repl String
banner MultiLine = pure "| "
banner SingleLine = pure ">>> "

-- Print the greeting when the interactive interpreter starts.
initial :: Repl ()
initial = liftIO $ putStrLn "Welcome to ISOCi"

-- Print the goodbye message and ask the interactive loop to exit.
final :: Repl ExitDecision
final = do
  liftIO $ putStrLn "Leaving IsoCi."
  return Exit

-- Associate each command name and abbreviation with the action it runs.
optionsList :: [(String , String -> Repl ())]
optionsList =
  [ ("help", helpCmd), ("h", helpCmd)
  , ("load", load), ("l", load)
  , ("matrix", toTypedMatrix), ("m", toTypedMatrix)
  , ("lm", loadMatrix)
  , ("lt", typeOfF), ("type", typeOfPg), ("t", typeOfPg)
  , ("quit", quit), ("q", quit)
  ]

-- >>> map fst optionsList
-- ["help","h","load","l","matrix","m","lm","lt","type","t","quit","q"]

-- | The help of every command, keyed by the command's name.
helpInfo :: [(String, CmdHelp)]
helpInfo = [ (cmd h, h) | h <- helpTable ]

-- >>> lookup ":load" helpInfo
-- Just (CmdHelp {cmd = ":load", short = ":l", args = ["<file>"], kind = General, help = "Evaluate <file>."})
-- >>> lookup ":nothing" helpInfo
-- Nothing

-- | One row per command: its name, short name, arguments, kind and help text. :help prints
-- the kinds in the order of CmdKind, and the commands of one kind in the order of this table.
helpTable :: [CmdHelp]
helpTable =
  [ CmdHelp "<exp>" "" [] General "Evaluate <exp>."
  , CmdHelp ":load" ":l" ["<file>"] General "Evaluate <file>."
  , CmdHelp ":matrix" ":m" ["<exp>"] General
      "Convert <exp> into a matrix according to its type if <exp> evaluates to an iso."
  , CmdHelp ":lm" "" ["<file>"] General
      "Convert <file> into a matrix according to its type if <file> evaluates to an iso."
  , CmdHelp ":type" ":t" ["<exp>"] General "Show the type of <exp>."
  , CmdHelp ":lt" "" ["<file>"] General "Show the type of <file>."
  , CmdHelp ":help" ":h" ["[<cmd>]"] General "Show help information for <cmd>. If <cmd> is not given, show all."
  , CmdHelp ":quit" ":q" [] General "Quit the program."
  ]

-- >>> length helpTable
-- 8
-- >>> head helpTable
-- CmdHelp {cmd = "<exp>", short = "", args = [], kind = General, help = "Evaluate <exp>."}

-- Give a heading for a group of related prompt commands.
showCmdKind :: CmdKind -> String
showCmdKind General = "Commands available from the prompt:"

-- >>> map showCmdKind [General]
-- ["Commands available from the prompt:"]

-- Join a command and its argument names, omitting a missing command form.
showCmdArgs :: String -> [String] -> [String]
showCmdArgs "" _ = []
showCmdArgs cmd args = [unwords $ cmd:args]

-- >>> showCmdArgs "" ["<file>"]
-- []
-- >>> showCmdArgs ":load" ["<file>"]
-- [":load <file>"]

-- Format long and short command forms with their indented help text.
showCmdHelp :: String -> CmdHelp -> String
showCmdHelp indent CmdHelp{cmd=c, short=s, args=a, kind=_, help=h} =
  form ++ "\n" ++ help where
  long = unwords (showCmdArgs c a)
  short = unwords (showCmdArgs s a)
  form = case short of
    [] -> indent ++ long
    _  -> indent ++ long ++ ", " ++ short
  help = indent ++ replicate 20 ' ' ++ h

-- >>> putStrLn (showCmdHelp "" (CmdHelp ":quit" ":q" [] General "Quit the program."))
-- :quit, :q
--                     Quit the program.
-- >>> putStrLn (showCmdHelp "  " (CmdHelp ":load" ":l" ["<file>"] General "Evaluate <file>."))
--   :load <file>, :l <file>
--                       Evaluate <file>.

-- Format all command descriptions, grouped by command kind.
showAllHelp :: String
showAllHelp = unlines $ concatMap (\(g,cs) -> [g, cs]) (zip cmdKinds cmdStrs) where
  cmdGroups :: [[CmdHelp]]
  cmdGroups = groupBy (\c1 c2 -> kind c1 == kind c2) $
    sortBy (\c1 c2 -> compare (kind c1) (kind c2)) $ map snd helpInfo

  cmdKinds :: [String]
  cmdKinds = [showCmdKind (kind c) ++ "\n" | c : _ <- cmdGroups]

  cmdStrs :: [String]
  cmdStrs = map (unlines . map (showCmdHelp "  ")) cmdGroups

-- Print one command's help when found, or the complete help table otherwise.
helpCmd :: String -> Repl ()
helpCmd key = case lookup key helpInfo of
  Just cmd -> liftIO $ putStrLn $ showCmdHelp "" cmd
  Nothing -> liftIO $ putStrLn showAllHelp

-- Evaluate a prompt entry and print its value on standard output.
eval :: String -> Repl ()
eval = liftIO . Cmd.eval stdout

-- Read the file named at the prompt and print its final program value.
load :: String -> Repl ()
load = liftIO . Cmd.evalFile stdout

-- Read the named file and print its checked program type.
typeOfF :: String -> Repl ()
typeOfF = liftIO . Cmd.typeOfFile stdout

-- Print the checked type of program text entered at the prompt.
typeOfPg :: String -> Repl ()
typeOfPg = liftIO . Cmd.typeOf stdout

-- Read the named file and print its program's finite matrix.
loadMatrix :: String -> Repl ()
loadMatrix = liftIO . Cmd.evalToMatrixFile stdout

-- Print the finite matrix of program text entered at the prompt.
toTypedMatrix :: String -> Repl ()
toTypedMatrix = liftIO . Cmd.evalToMatrix stdout

-- Print the goodbye message and exit, ignoring any command arguments.
quit :: String -> Repl ()
quit = const $ do
  liftIO $ do
    putStrLn "Leaving IsoCi."
    exitSuccess

-- Suggest built-in command names beginning with the typed prefix.
completer :: WordCompleter IO
completer n = do
  let names = [":help", ":h", ":load", ":l", ":lm", ":lt",
               ":matrix", ":m", ":type", ":t", ":paste", ":quit", ":q"]
  pure $ filter (isPrefixOf n) names

-- >>> completer ":l"
-- [":load",":l",":lm",":lt"]
-- >>> completer ":x"
-- []

-- Complete file names after file commands and command names elsewhere.
prefixCompleter :: CompleterStyle IO
prefixCompleter = Repline.Prefix (wordCompleter completer)
  [(":l", fileCompleter), (":load", fileCompleter),
   (":lm", fileCompleter), (":lt", fileCompleter)]

-- Start the prompt with command dispatch, multiline paste and completion.
repl :: IO ()
repl = evalRepl
  banner
  eval
  optionsList
  (Just ':')
  (Just "paste")
  prefixCompleter
  initial
  final
