-- | Build a matrix from the images of the input basis values.
-- Inputs label columns and outputs label rows, in the order given by Expand.

module Convert (matrixize, matrixizeScale, matrixizeEntangled, isUnitary, isUnitaryWithin, renderMatrix) where

import Syntax
import Data.Matrix
import qualified Data.Set as Set

-- Keep empty matrix dimensions visible without invoking the library's partial printer.
renderMatrix :: Show a => Matrix a -> String
renderMatrix m
  | nrows m == 0 || ncols m == 0 = "empty matrix " ++ show (nrows m) ++ " x " ++ show (ncols m)
  | otherwise = show m

-- >>> renderMatrix (zero 0 1 :: Matrix Scale)
-- "empty matrix 0 x 1"

-- Return the zero-based position of each item in a list.
listToIndices :: [a] -> [Int]
listToIndices l = listToIndicesAcc l 0

-- >>> listToIndices ""
-- []
-- >>> listToIndices "abc"
-- [0,1,2]

-- Number list positions from the supplied starting index.
listToIndicesAcc :: [a] -> Int -> [Int]
listToIndicesAcc [] _ = []
listToIndicesAcc (_ : tl) acc = acc : listToIndicesAcc tl (acc + 1)

-- >>> listToIndicesAcc "ab" 5
-- [5,6]

-- Assign indices to the sorted distinct values in a list.
indexMap :: (Ord a) => [a] -> [(a , Int)]
indexMap l = zip l' idx where
  l' = Set.toAscList $ Set.fromList l
  idx = listToIndices l'

-- >>> indexMap ([] :: [Int])
-- []
-- >>> indexMap "cab"
-- [('a',0),('b',1),('c',2)]
-- >>> indexMap "abca"
-- [('a',0),('b',1),('c',2)]

-- Return a value's recorded index, using -1 when the value is absent.
collectIndex :: (Ord a) => [(a , Int)] -> a -> Int
collectIndex valMap val =
  case lookup val valMap of
    Just b -> b
    Nothing -> -1

-- >>> collectIndex [('a', 0), ('b', 1)] 'b'
-- 1
-- >>> collectIndex [('a', 0)] 'z'
-- -1

-- Build amplitude columns with rows in the supplied output-key order.
matrixizeScale :: (Ord a) => [[(Scale , a)]] -> [a] -> Matrix Scale
matrixizeScale scaled keys = matrix (length keys) (length scaled) fill where
  fill (x , y) = do
    -- impossible: matrix calls fill with 1 <= x <= length keys and 1 <= y <= length scaled.
    let (vals, key) = (scaled !! (y - 1), keys !! (x - 1))
    sum [s | (s, value) <- vals, value == key]

-- >>> matrixizeScale [[(1, "x")]] ["x"]
-- ┌            ┐
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> matrixizeScale [[(0.6, "0"), (0.8, "1")], [(0.8, "0"), (-0.6, "1")]] ["0", "1"]
-- ┌                             ┐
-- │    0.6 :+ 0.0    0.8 :+ 0.0 │
-- │    0.8 :+ 0.0 (-0.6) :+ 0.0 │
-- └                             ┘
-- >>> matrixizeScale [[(1, "back 0")], [(1, "exit 0")], [(1, "exit 1")], [(1, "back 1")]] ["exit 0", "exit 1", "back 0", "back 1"]
-- ┌                                             ┐
-- │ 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 0.0 :+ 0.0 0.0 :+ 0.0 1.0 :+ 0.0 │
-- └                                             ┘

-- Give a value's basis column in sorted distinct-value order, or zero if absent.
matrixize :: (Ord a) => [a] -> a -> Matrix Scale
matrixize vals val = matrix (length valMap) 1 fill where
  valMap = indexMap vals
  idx = collectIndex valMap val
  fill (x , _) = if (x - 1) == idx then 1 else 0

-- >>> matrixize "ab" 'b'
-- ┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 1.0 :+ 0.0 │
-- └            ┘
-- >>> matrixize "ab" 'z'
-- ┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘

-- Build one amplitude column in the supplied output-key order.
matrixizeEntangled :: (Ord a) => [(Scale, a)] -> [a] -> Matrix Scale
matrixizeEntangled scaled keys = matrix (length keys) 1 fill where
  fill (x , _) = do
    -- impossible: matrix calls fill with 1 <= x <= length keys.
    let key = keys !! (x - 1)
    sum [s | (s, value) <- scaled, value == key]

-- >>> matrixizeEntangled [] "ab"
-- ┌            ┐
-- │ 0.0 :+ 0.0 │
-- │ 0.0 :+ 0.0 │
-- └            ┘
-- >>> matrixizeEntangled [(0.6, 'a'), (0.8, 'b')] "ab"
-- ┌            ┐
-- │ 0.6 :+ 0.0 │
-- │ 0.8 :+ 0.0 │
-- └            ┘

-- Compare corresponding entries of equal-sized real matrices within an absolute tolerance.
isClose :: Double -> Matrix Double -> Matrix Double -> Bool
isClose eps m1 m2 = foldl (\e a -> a && e) True $
                    elementwise (\e1 e2 -> abs (e1 - e2) <= eps) m1 m2

-- >>> isClose 1e-5 (fromLists [[1]]) (fromLists [[1.000001]])
-- True
-- >>> isClose 1e-5 (fromLists [[2]]) (fromLists [[1]])
-- False
-- >>> isClose 1e-5 (fromLists [[0]]) (fromLists [[1]])
-- False

-- Test square-matrix unitarity entry by entry with tolerance 1e-5.
isUnitary :: Matrix Scale -> Bool
isUnitary = isUnitaryWithin 1e-5

-- Use the supplied entrywise tolerance when testing a square matrix for unitarity.
isUnitaryWithin :: Double -> Matrix Scale -> Bool
isUnitaryWithin eps mat =
  if nrows mat == ncols mat
  then isClose eps (magnitude <$> (mat * matT)) (identity $ nrows mat)
  else False
  where
    matT = conjugate <$> transpose mat

-- >>> isUnitaryWithin 1e-9 (fromLists [[0.6, 0.8], [0.8, -0.6]])
-- True
-- >>> isUnitaryWithin 1e-9 (fromLists [[0.6, -0.8], [0.8, -0.6]])
-- False

-- >>> isUnitary (identity 2)
-- True
-- >>> isUnitary (fromLists [[0.6, 0.8], [0.8, -0.6]])
-- True
-- >>> isUnitary (fromLists [[1, 1]])
-- False
-- >>> isUnitary (fromLists [[0.5, 0.5], [0.5, -0.5]])
-- False
