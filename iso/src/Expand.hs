-- | List the basis values of a finite type. Left values precede right values.
-- In a pair the second component varies fastest.

module Expand (expandType) where

import Syntax

-- Prefix refusals from the finite basis enumeration.
moduleName :: String
moduleName = "Convert: "

-- >>> moduleName
-- "Convert: "

-- List closed values in sum/product basis order, refusing infinite or open types.
expandType :: BaseType -> Result [ProgramBaseValue]
expandType BTyZero = return []
expandType BTyUnit = return [PBValUnit]
expandType BTyInt = Left $ moduleName ++ "Infinite type is not supported yet, given: " ++ show BTyInt
expandType (BTyList ty) = Left $ moduleName ++ "Infinite type is not supported yet, given: " ++ show (BTyList ty)
expandType (BTyVar var) = Left $ moduleName ++ "Cannot expand a type variable " ++ show var
expandType (BTySum left right) = do
  lhs <- expandType left
  rhs <- expandType right
  return $ (map PBValLeft lhs) ++ (map PBValRight rhs)
expandType (BTyProd hd tl) = do
  hdV <- expandType hd
  tlV <- expandType tl
  return [PBValPair h t | h <- hdV, t <- tlV]
expandType (BTyMu var body) =
  Left $ moduleName ++ "Recursive type is not supported yet, given: " ++ show (BTyMu var body)

-- >>> expandType BTyUnit
-- Right [unit]
-- >>> let qubit = BTySum BTyUnit BTyUnit
-- >>> expandType qubit
-- Right [left unit,right unit]
-- >>> expandType BTyInt
-- Left "Convert: Infinite type is not supported yet, given: Int"
-- >>> expandType (BTyVar "a")
-- Left "Convert: Cannot expand a type variable \"a\""
-- >>> let qubitTimesQubit = BTyProd qubit qubit
-- >>> expandType qubitTimesQubit
-- Right [<left unit, left unit>,<left unit, right unit>,<right unit, left unit>,<right unit, right unit>]
-- >>> let qubitPlusQubit = BTySum qubit qubit
-- >>> expandType qubitPlusQubit
-- Right [left left unit,left right unit,right left unit,right right unit]
