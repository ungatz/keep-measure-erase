-- | Check the columns of a finite clause table. Each input labels a column
-- of complex amplitudes indexed by output. Its squared norm must be within
-- @1e-9@ of one, and the magnitude of each pair's inner product must be at
-- most @1e-9@. The same checks run after coherent feedback eliminates the
-- returning basis values.
module Columns (checkColumns, checkTraceColumns) where

import Control.Monad (unless)
import qualified Data.Complex as C
import Data.List (tails)
import qualified Data.Map.Strict as Map

-- Check each Gram entry and report the first value outside the absolute tolerance.
checkColumns :: Ord k => String -> (Double -> String) -> [(String, Map.Map k (C.Complex Double))] -> Either String ()
checkColumns prefix num columns = do
  mapM_ norm columns
  mapM_ orthogonal [(a, b) | a : rest <- tails columns, b <- rest]
  where
    -- Require one column's squared norm to be one within the numerical tolerance.
    norm (v, col) =
      let n2 = sum [C.magnitude s ^ (2 :: Int) | s <- Map.elems col]
      in unless (abs (n2 - 1) <= 1e-9) $
         Left $ prefix ++ "the column of the clause for " ++ v ++ " has squared norm " ++ num n2 ++ ", expected 1"
    -- Require the inner product of two columns to vanish within the tolerance.
    orthogonal ((v, col), (w, col')) =
      let ip = C.magnitude $ sum $ Map.intersectionWith (\a b -> C.conjugate a * b) col col'
      in unless (ip <= 1e-9) $
         Left $ prefix ++ "the columns of the clauses for " ++ v ++ " and " ++ w ++
         " are not orthogonal, the modulus of their inner product is " ++ num ip

-- >>> checkColumns "" show [("u", Map.singleton () 1)]
-- Right ()
-- >>> checkColumns "" show [("u", Map.singleton () 1), ("v", Map.singleton () (0 C.:+ 1))]
-- Left "the columns of the clauses for u and v are not orthogonal, the modulus of their inner product is 1.0"

-- A coherent trace should still be an isometry after its returning basis values are eliminated.
checkTraceColumns :: Ord k => [(String, Map.Map k (C.Complex Double))] -> Either String ()
checkTraceColumns = checkColumns "numerical refusal after coherent elimination: " show

-- >>> checkTraceColumns [("u", Map.singleton () 0)]
-- Left "numerical refusal after coherent elimination: the column of the clause for u has squared norm 0.0, expected 1"
