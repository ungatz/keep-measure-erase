-- | Read declarations followed by a term, an iso or a combinator program.
-- The loop tags @exit@ and @back@ stand for @left@ and @right@.

{-# language StrictData #-}
{-# language TemplateHaskell #-}

module FlatParser (
  parseDefsPg,
  parseDefsFloor
  ) where


import qualified Data.ByteString as B
import Data.List (foldl')
import Data.Ratio ((%))

import FlatParse.Basic as F hiding (Parser, runParser, string, cut)
import FlatParse.Common.Parser (PureMode)
import FlatParse.Examples.BasicLambda.Lexer hiding (isKeyword)
import FlatParse.Examples.BasicLambda.Parser (Name, digit)
import Syntax as Syntax

-- The prefix attached to refusals reported by this parser.
moduleName :: String
moduleName = "Parser: "

-- >>> moduleName
-- "Parser: "

-- General type for disambiguity
data GType =
  GZero
  | GUnit
  | GInt
  | GList GType
  | GVar String
  | GSum GType GType
  | GProd GType GType
  | GMu String GType
  | GDArr GType GType
  | GArr GType GType
  deriving (Eq, Ord)

-- >>> GUnit
-- Unit
-- >>> GSum GUnit GUnit
-- (Unit + Unit)
-- >>> GDArr GUnit GUnit
-- (Unit <-> Unit)
-- >>> GArr (GDArr GUnit GUnit) (GDArr GInt GInt)
-- (Unit <-> Unit) -> (Int <-> Int)

-- Print a parsed type before its base/iso classification.
instance Show GType where
  show GZero = "0"
  show GUnit = "Unit"
  show GInt = "Int"
  show (GList t) = "[" ++ show t ++ "]"
  show (GVar var) = var
  show (GSum lt rt) = "(" ++ show lt ++ " + " ++ show rt ++ ")"
  show (GProd lt rt) = "(" ++ show lt ++ " x " ++ show rt ++ ")"
  show (GMu var bodyT) = "Mu " ++ var ++ ". " ++ show bodyT
  show (GDArr lt rt) = "(" ++ show lt ++ " <-> " ++ show rt ++ ")"
  show (GArr vT bodyT) = show vT ++ " -> " ++ show bodyT

-- Read literal digits before choosing the range required by their use.
natural :: Parser Integer
natural = token (foldl' (\acc d -> 10 * acc + toInteger d) 0 <$> some digit)

-- >>> parseWith natural "18446744073709551616"
-- Right 18446744073709551616

-- Read a nonnegative machine integer without silently wrapping its value.
int :: Parser Int
int = do
  n <- natural
  if n <= toInteger (maxBound :: Int)
    then return (fromInteger n)
    else empty `cut'` Msg "an integer no greater than maxBound :: Int"

-- >>> parseWith int "0"
-- Right 0
-- >>> parseWith int (show (maxBound :: Int)) == Right (maxBound :: Int)
-- True
-- >>> either (const True) (const False) (parseWith int (show (toInteger (maxBound :: Int) + 1)))
-- True
-- >>> either (const True) (const False) (parseWith int "18446744073709551616")
-- True

-- Recognize a reserved word only when it fills the given text span.
isKeyword :: Span -> Parser ()
isKeyword spn = inSpan spn $ do
  $(switch [| case _ of
      "Unit"  -> pure ()
      "Zero"  -> pure ()
      "zero"  -> pure ()
      "Int"   -> pure ()
      "mu"    -> pure ()
      "μ"    -> pure ()
      "fix"    -> pure ()
      "trace"  -> pure ()
      "dagger" -> pure ()
      "exit"   -> pure ()
      "back"   -> pure ()
      "Qubit"  -> pure ()
      "unit"  -> pure ()
      "left"  -> pure ()
      "right" -> pure ()
      "let"   -> pure ()
      "in"    -> pure () |])
  eof

-- >>> parseWith (withSpan (skipMany identChar) (\_ spn -> isKeyword spn)) "unit"
-- Right ()
-- >>> parseWith (withSpan (skipMany identChar) (\_ spn -> isKeyword spn)) "units"
-- Left "Invalid input!"

-- Read a name as bytes, refusing reserved words.
ident :: Parser Name
ident = token $ byteStringOf $
  withSpan (identStartChar *> skipMany identChar) (\_ spn -> fails (isKeyword spn))

-- >>> parseWith ident "x"
-- Right "x"
-- >>> parseWith ident "left"
-- Left "Invalid input!"

-- Read a name and return its text as a String.
identifier :: Parser String
identifier = utf8ToStr <$> ident

-- >>> parseWith identifier "x"
-- Right "x"
-- >>> parseWith identifier "flipBody"
-- Right "flipBody"
-- >>> parseWith identifier "trace"
-- Left "Invalid input!"

-- Read the source iso arrow, written <-> or ↔.
dArrow :: ParserT PureMode Error ()
dArrow = $(symbol "<->") <|> $(symbol "↔")

-- >>> parseWith dArrow "<->"
-- Right ()
-- >>> parseWith dArrow "↔"
-- Right ()

-- Read the higher-order function arrow, written -> or →.
arrow :: ParserT PureMode Error ()
arrow = $(symbol "->") <|> $(symbol "→")

-- >>> parseWith arrow "->"
-- Right ()
-- >>> parseWith arrow "→"
-- Right ()

-- Read the base-type product symbol, written x or ×.
prod :: ParserT PureMode Error ()
prod = $(symbol "x") <|> $(symbol "×") <|> $(symbol "⊗")

-- >>> parseWith prod "x"
-- Right ()
-- >>> parseWith prod "×"
-- Right ()

-- Read the type-annotation separator, written :: or ∷.
dColon :: ParserT PureMode Error ()
dColon = $(symbol "::") <|> $(symbol "∷")

-- >>> parseWith dColon "::"
-- Right ()
-- >>> parseWith dColon "∷"
-- Right ()

-- Read the type-annotation separator, reporting its absence at this position.
dColon' :: ParserT PureMode Error ()
dColon' = $(symbol' "::") <|> $(symbol' "∷")

-- >>> parseWith dColon' "::"
-- Right ()
-- >>> parseWith dColon' ":"
-- Left "Precise (Pos {unPos = 1}) (Lit \"::\")"

-- Read the recursive-type keyword, written mu or μ.
mu :: ParserT PureMode Error ()
mu = $(keyword "mu") <|> $(keyword "μ")

-- >>> parseWith mu "mu"
-- Right ()
-- >>> parseWith mu "μ"
-- Right ()
-- >>> parseWith mu "mux"
-- Left "Invalid input!"

-- use TH to write this so it's feasible to do `C <$> parens p` with nary
-- constructors?
-- Read the given form between parentheses.
parens :: ParserT PureMode Error a -> ParserT PureMode Error a
parens p = $(symbol "(") *> p <* $(symbol' ")")

-- >>> parseWith (parens pBTyUnit) "(Unit)"
-- Right Unit
-- >>> parseWith (parens pBTyUnit) "(Unit"
-- Left "Precise (Pos {unPos = 0}) (Lit \")\")"

-- Read the given form between square brackets.
brackets :: ParserT PureMode Error a -> ParserT PureMode Error a
brackets p = $(symbol "[") *> p <* $(symbol' "]")

-- >>> parseWith (brackets pBTyUnit) "[Unit]"
-- Right Unit

-- Read the given form between braces.
braces :: ParserT PureMode Error a -> ParserT PureMode Error a
braces p = $(symbol "{") *> p <* $(symbol' "}")

-- >>> parseWith (braces pBTyUnit) "{Unit}"
-- Right Unit

-- Read the given form between angle brackets.
angle :: ParserT PureMode Error a -> ParserT PureMode Error a
angle p = ($(symbol "<") *> p <* $(symbol' ">")) <|>
  ($(symbol "⟨") *> p <* $(symbol' "⟩"))

-- >>> parseWith (angle pBTyUnit) "<Unit>"
-- Right Unit

-- BaseType
-- Read Unit as the type with one basis value.
pBTyUnit :: ParserT PureMode Error BaseType
pBTyUnit = BTyUnit <$ ($(keyword "Unit") <|> $(symbol "1"))

-- The empty type has no basis values.
pBTyZero :: Parser BaseType
pBTyZero = BTyZero <$ ($(keyword "Zero") <|> $(symbol "0"))

-- >>> parseWith pBTyUnit "Unit"
-- Right Unit
-- >>> parseWith pBTyUnit "Int"
-- Left "Invalid input!"

-- Read the inherited Int type.
pBTyInt :: ParserT PureMode Error BaseType
pBTyInt = BTyInt <$ $(keyword "Int")

-- >>> parseWith pBTyInt "Int"
-- Right Int

-- Read a list type and the base type of its elements.
pBTyList :: ParserT PureMode Error BaseType
pBTyList = BTyList <$> (brackets pBaseType)

-- >>> parseWith pBTyList "[Int]"
-- Right [Int]
-- >>> parseWith pBTyList "[[Unit + Unit]]"
-- Right [[(Unit + Unit)]]

-- Qubit is Unit + Unit.
pBTyQubit :: ParserT PureMode Error BaseType
pBTyQubit = BTySum BTyUnit BTyUnit <$ $(keyword "Qubit")

-- >>> parseWith pBTyQubit "Qubit"
-- Right (Unit + Unit)

-- Read a base-type variable.
pBTyVar :: ParserT PureMode Error BaseType
pBTyVar = BTyVar <$> identifier

-- >>> parseWith pBTyVar "a"
-- Right a
-- >>> parseWith pBTyVar "Unit"
-- Left "Invalid input!"

-- Read a recursive type binder and its base-type body.
pBTyMu :: ParserT PureMode Error BaseType
pBTyMu = do
  mu
  var <- identifier
  $(symbol' ".")
  body <- pBaseType
  return $ BTyMu var body

-- >>> parseWith pBTyMu "mu x. Unit + x"
-- Right Mu x. (Unit + x)

-- Read a base type grouped by parentheses.
pBTyParen :: ParserT PureMode Error BaseType
pBTyParen = parens pBaseType

-- >>> parseWith pBTyParen "(Unit + Unit)"
-- Right (Unit + Unit)

-- Read one base-type atom, including a parenthesized type.
pBaseProdStart :: ParserT PureMode Error BaseType
pBaseProdStart =
  pBTyZero <|> pBTyUnit <|>
  pBTyInt <|>
  pBTyQubit <|>
  pBTyMu <|>
  pBTyVar <|>
  pBTyList <|>
  pBTyParen

-- >>> parseWith pBaseProdStart "Qubit"
-- Right (Unit + Unit)
-- >>> parseWith pBaseProdStart "Unit + Unit"
-- Left "Incomplete input:\nUnit + Unit"

-- Read a base-type atom and an optional product remainder.
pBaseStart :: ParserT PureMode Error BaseType
pBaseStart = do
  l <- pBaseProdStart
  ty <- optional (prod *> pBaseType)
  case ty of
    Just r -> return $ BTyProd l r
    Nothing -> return l

-- >>> parseWith pBaseStart "Unit x Int"
-- Right (Unit x Int)
-- >>> parseWith pBaseStart "Unit x Int x Unit"
-- Right (Unit x (Int x Unit))

-- Read a base type, including a sum with a right-hand remainder.
pBaseType :: ParserT PureMode Error BaseType
pBaseType = do
  l <- pBaseStart
  ty <- optional ($(symbol "+") *> pBaseType)
  case ty of
    Just r -> return $ BTySum l r
    Nothing -> return l

-- >>> parseWith pBaseType "Unit"
-- Right Unit
-- >>> parseWith pBaseType "Unit + Unit + Unit"
-- Right (Unit + (Unit + Unit))
-- >>> parseWith pBaseType "Unit x Unit + Unit"
-- Right (Unit x (Unit + Unit))
-- >>> parseWith pBaseType "(Unit + Unit) + (Unit + Unit)"
-- Right ((Unit + Unit) + (Unit + Unit))
-- >>> parseWith pBaseType "Qubit + Qubit"
-- Right ((Unit + Unit) + (Unit + Unit))

-- Read Unit before deciding whether the surrounding type is a base or iso type.
pMixTyUnit :: ParserT PureMode Error GType
pMixTyUnit = GUnit <$ ($(keyword "Unit") <|> $(symbol "1"))

-- >>> parseWith pMixTyUnit "Unit"
-- Right Unit

-- Read Int before deciding whether the surrounding type is a base or iso type.
pMixTyInt :: ParserT PureMode Error GType
pMixTyInt = GInt <$ $(keyword "Int")

-- >>> parseWith pMixTyInt "Int"
-- Right Int

-- Read a list whose element type has not yet been checked as a base type.
pMixTyList :: ParserT PureMode Error GType
pMixTyList = GList <$> (brackets pMixType)

-- >>> parseWith pMixTyList "[Int]"
-- Right [Int]

-- Read Qubit as Unit + Unit in a type awaiting classification.
pMixTyQubit :: ParserT PureMode Error GType
pMixTyQubit = GSum GUnit GUnit <$ $(keyword "Qubit")

-- >>> parseWith pMixTyQubit "Qubit"
-- Right (Unit + Unit)

-- Read a type variable before classifying the surrounding type.
pMixTyVar :: ParserT PureMode Error GType
pMixTyVar = GVar <$> identifier

-- >>> parseWith pMixTyVar "a"
-- Right a

-- Read a recursive binder whose body awaits base-type checking.
pMixTyMu :: ParserT PureMode Error GType
pMixTyMu = do
  mu
  var <- identifier
  $(symbol' ".")
  body <- pMixType
  return $ GMu var body

-- >>> parseWith pMixTyMu "mu x. Unit + x"
-- Right Mu x. (Unit + x)

-- Read a grouped type before classifying it as a base or iso type.
pMixTyParen :: ParserT PureMode Error GType
pMixTyParen = parens pMixType

-- >>> parseWith pMixTyParen "(Unit <-> Unit)"
-- Right (Unit <-> Unit)

-- Read one type atom before checking any surrounding arrows or products.
pMixProdStart :: ParserT PureMode Error GType
pMixProdStart =
  (GZero <$ ($(keyword "Zero") <|> $(symbol "0"))) <|>
  pMixTyUnit <|>
  pMixTyInt <|>
  pMixTyQubit <|>
  pMixTyMu <|>
  pMixTyVar <|>
  pMixTyList <|>
  pMixTyParen

-- >>> parseWith pMixProdStart "Qubit"
-- Right (Unit + Unit)

-- Read a type atom and an optional source iso arrow with its result type.
pMixDArrStart :: ParserT PureMode Error GType
pMixDArrStart = do
  l <- pMixProdStart
  ty <- optional (dArrow *> pMixType)
  case ty of
    Just r -> return $ GDArr l r
    Nothing -> return l

-- >>> parseWith pMixDArrStart "Unit <-> Unit"
-- Right (Unit <-> Unit)
-- >>> parseWith pMixDArrStart "Unit"
-- Right Unit

-- Read a type and an optional higher-order arrow with its result type.
pMixArrStart :: ParserT PureMode Error GType
pMixArrStart = do
  l <- pMixDArrStart
  ty <- optional (arrow *> pMixType)
  case ty of
    Just r -> return $ GArr l r
    Nothing -> return l

-- >>> parseWith pMixArrStart "(Unit <-> Unit) -> Int <-> Int"
-- Right (Unit <-> Unit) -> (Int <-> Int)

-- Read a type and an optional product with its right-hand type.
pMixStart :: ParserT PureMode Error GType
pMixStart = do
  l <- pMixArrStart
  ty <- optional (prod *> pMixType)
  case ty of
    Just r -> return $ GProd l r
    Nothing -> return l

-- >>> parseWith pMixStart "Unit x Int"
-- Right (Unit x Int)

-- Read a type with optional sum, product and arrow parts.
pMixType :: ParserT PureMode Error GType
pMixType = do
  l <- pMixStart
  ty <- optional ($(symbol "+") *> pMixType)
  case ty of
    Just r -> return $ GSum l r
    Nothing -> return l

-- >>> parseWith pMixType "Unit"
-- Right Unit
-- >>> parseWith pMixType "Qubit <-> Qubit"
-- Right ((Unit + Unit) <-> (Unit + Unit))
-- >>> parseWith pMixType "Unit <-> Unit + Unit"
-- Right (Unit <-> (Unit + Unit))
-- >>> parseWith pMixType "(Unit <-> Unit) -> (Int <-> Int)"
-- Right (Unit <-> Unit) -> (Int <-> Int)
-- >>> parseWith pMixType "(Qubit + Qubit) <-> (Qubit + Qubit)"
-- Right (((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit)))

-- Convert a parsed type to a base type, refusing iso arrows.
toBaseType :: GType -> Syntax.Result BaseType
toBaseType GZero = return BTyZero
toBaseType GUnit = return BTyUnit
toBaseType GInt = return BTyInt
toBaseType (GList gty) = do
  bty <- toBaseType gty
  return $ BTyList bty
toBaseType (GVar var) = return (BTyVar var)
toBaseType (GSum ty1 ty2) = do
  bty1 <- toBaseType ty1
  bty2 <- toBaseType ty2
  return $ BTySum bty1 bty2
toBaseType (GProd ty1 ty2) = do
  bty1 <- toBaseType ty1
  bty2 <- toBaseType ty2
  return $ BTyProd bty1 bty2
toBaseType (GMu var ty) = do
  bty <- toBaseType ty
  return $ BTyMu var bty
toBaseType (GDArr ty1 ty2) = Left $ moduleName ++ "Expect a base type, given an iso type: " ++ show (GDArr ty1 ty2)
toBaseType (GArr ty1 ty2) = Left $ moduleName ++ "Expect a base type, given an iso type: " ++ show (GArr ty1 ty2)

-- >>> toBaseType GUnit
-- Right Unit
-- >>> toBaseType (GSum GUnit (GProd GInt GInt))
-- Right (Unit + (Int x Int))
-- >>> toBaseType (GDArr GUnit GUnit)
-- Left "Parser: Expect a base type, given an iso type: (Unit <-> Unit)"

-- Convert a parsed arrow type to an iso type, or report its mismatch.
toIsoType :: GType -> Syntax.Result IsoType
toIsoType (GDArr ty1 ty2) = do
  bty1 <- toBaseType ty1
  bty2 <- toBaseType ty2
  return $ (ITyBase bty1 bty2)
toIsoType (GArr ty1 ty2) = do
  ity1 <- toIsoType ty1
  case ity1 of
    (ITyBase bty1 bty2) -> do
      ity2 <- toIsoType ty2
      return $ ITyFun bty1 bty2 ity2
    ty -> Left $ moduleName ++ "Invalid argument type, expect a `<->` type, given: " ++ show ty
toIsoType ty = Left $ moduleName ++ "Invalid iso type, expect a `<->` or an `->` type, given: " ++ show ty

-- >>> toIsoType (GDArr GUnit GUnit)
-- Right Unit <-> Unit
-- >>> toIsoType GUnit
-- Left "Parser: Invalid iso type, expect a `<->` or an `->` type, given: Unit"
-- >>> toIsoType (GArr (GDArr GUnit GUnit) (GDArr GInt GInt))
-- Right (Unit <-> Unit) -> Int <-> Int
-- >>> toIsoType (GArr GUnit (GDArr GInt GInt))
-- Left "Parser: Invalid iso type, expect a `<->` or an `->` type, given: Unit"

-- Value
-- Read unit as the sole basis value of Unit.
pValUnit :: ParserT PureMode Error Value
pValUnit = ValUnit <$ ($(keyword "unit") <|> $(symbol "*"))

-- >>> parseWith pValUnit "unit"
-- Right unit

-- Read an integer value; its use as a Qubit value is checked later.
pValInt :: ParserT PureMode Error Value
pValInt  = ValInt <$> int

-- >>> parseWith pValInt "0"
-- Right 0
-- >>> parseWith pValInt "32"
-- Right 32

-- Read a successor applied to an inherited integer pattern or value.
pValSuc :: ParserT PureMode Error Value
pValSuc  = ValSuc <$> ($(keyword "suc") *> pValStart)

-- >>> parseWith pValSuc "suc 2"
-- Right suc 2

-- Read the empty-list value.
pValEmpty :: ParserT PureMode Error Value
pValEmpty = ValEmpty <$ $(symbol "[") <* $(symbol "]")

-- >>> parseWith pValEmpty "[]"
-- Right []
-- >>> parseWith pValEmpty "[ ]"
-- Right []

-- Read a value variable.
pValVar :: ParserT PureMode Error Value
pValVar  = ValVar <$> identifier

-- >>> parseWith pValVar "x"
-- Right x

-- Read left or exit with its payload, preserving the left tag.
pValLInj :: ParserT PureMode Error Value
pValLInj = ValLInj <$> (($(keyword "left") <|> $(keyword "exit")) *> pValStart)

-- >>> parseWith pValLInj "left unit"
-- Right left unit
-- >>> parseWith pValLInj "exit 0"
-- Right left 0

-- Read right or back with its payload, preserving the right tag.
pValRInj :: ParserT PureMode Error Value
pValRInj = ValRInj <$> (($(keyword "right") <|> $(keyword "back")) *> pValStart)

-- >>> parseWith pValRInj "right unit"
-- Right right unit
-- >>> parseWith pValRInj "back (left x)"
-- Right right left x

-- Read comma-separated values as a right-nested pair.
pValPair :: ParserT PureMode Error Value
pValPair = angle (do
  v1 <- pValue
  vs <- some ($(symbol ",") *> pValue)
  return $ nestPairs v1 vs) where
  nestPairs v [] = v
  nestPairs v (v':vs') = ValPair v (nestPairs v' vs')

-- >>> parseWith pValPair "<0, 1>"
-- Right <0, 1>
-- >>> parseWith pValPair "<0, 1, x>"
-- Right <0, <1, x>>
-- >>> parseWith pValPair "<0,1>"
-- Right <0, 1>

-- Read a value grouped by parentheses.
pValParen :: ParserT PureMode Error Value
pValParen = parens pValue

-- >>> parseWith pValParen "(left unit)"
-- Right left unit

-- Read a value, including a list assembled with colons.
pValStart :: ParserT PureMode Error Value
pValStart = pListValColon

-- >>> parseWith pValStart "1:2:[]"
-- Right 1:[2]

-- Read a value and any following colon-separated list parts.
pListValColon :: ParserT PureMode Error Value
pListValColon = do
  tm <- pListVal
  tms <- many ($(symbol ":") *> pValStart)
  return $ makeColonVal tm tms

-- >>> parseWith pListValColon "1"
-- Right 1
-- >>> parseWith pListValColon "1:[]"
-- Right [1]

-- Assemble a value and its following list parts into cons cells.
makeColonVal :: Value -> [Value] -> Value
makeColonVal tm [] = tm
makeColonVal tm (tm':tms) = ValCons tm (makeColonVal tm' tms)

-- >>> makeColonVal (ValInt 1) []
-- 1
-- >>> makeColonVal (ValInt 1) [ValInt 2, ValEmpty]
-- 1:[2]

-- Read a bracketed, comma-separated list of values.
pListValComma :: ParserT PureMode Error Value
pListValComma = do
  $(symbol "[")
  tm <- pValue
  tms <- many ($(symbol ",") *> pValue)
  $(symbol "]")
  return $ makeCommaVal (tm:tms)

-- >>> parseWith pListValComma "[1]"
-- Right [1]
-- >>> parseWith pListValComma "[1, 2]"
-- Right 1:[2]

-- Assemble the values of a written list, ending with the empty list.
makeCommaVal :: [Value] -> Value
makeCommaVal [] = ValEmpty
makeCommaVal (tm:tms) = ValCons tm (makeCommaVal tms)

-- >>> makeCommaVal []
-- []
-- >>> makeCommaVal [ValInt 1, ValInt 2]
-- 1:[2]

-- Read a value atom, including a list or a parenthesized value.
pListVal :: ParserT PureMode Error Value
pListVal =
  pValUnit <|>
  pValEmpty <|>
  pValInt <|>
  pValSuc <|>
  pValLInj <|>
  pValRInj <|>
  pValPair <|>
  pValVar <|>
  pListValComma <|>
  pValParen

-- >>> parseWith pListVal "unit"
-- Right unit
-- >>> parseWith pListVal "[unit, unit]"
-- Right unit:[unit]

-- Read a value and retain its optional base-type annotation.
pValue :: ParserT PureMode Error Value
pValue = do
  first <- pValStart
  rest <- optional (dColon *> pBaseType)
  case rest of
    Just ty -> return $ ValAnn first ty
    Nothing -> return first

-- >>> parseWith pValue "x"
-- Right x
-- >>> parseWith pValue "x :: Qubit"
-- Right x
-- >>> parseWith pValue "left x :: Unit + Unit"
-- Right left x

-- Exp
-- Read a value as an output expression.
pExpVal :: Parser Exp
pExpVal = ExpVal <$> pValue

-- >>> parseWith pExpVal "left y"
-- Right left y

-- Read a local source iso application and the expression using its result.
pExpLet :: Parser Exp
pExpLet = do
  $(keyword "let")
  pat <- pPattern
  $(symbol' "=")
  iso <- pIso
  pat' <- pPattern
  $(keyword' "in")
  body <- pExp
  return $ ExpLet pat iso pat' body

-- >>> parseWith pExpLet "let y = X x in left y"
-- Right let y = X x in left y
-- >>> parseWith pExpLet "let y = X x in [0.6 * left y + 0.8 * right y]"
-- Right let y = X x in ((0.6 :+ 0.0) * left y + (0.8 :+ 0.0) * right y)

-- Read a decimal with digits on both sides of the point.
double :: Parser Double
double = token $ do
  whole <- some digit
  $(char '.')
  frac <- some digit
  let wholeVal = foldl (\acc e -> acc * 10.0 + fromIntegral e) 0.0 whole
  let fracVal = foldr (\e acc -> acc / 10.0 + fromIntegral e / 10) 0.0 frac
  let value = wholeVal + fracVal
  representableScalar (any (/= 0) whole || any (/= 0) frac) value

-- >>> parseWith double "0.25"
-- Right 0.25
-- >>> parseWith double "1"
-- Left "Invalid input!"

-- A nonzero source amplitude must survive rounding, since exact zero can delete a return.
representableScalar :: Bool -> Double -> Parser Double
representableScalar nonzero value
  | isInfinite value || isNaN value = empty `cut'` Msg "a finite scalar coefficient"
  | nonzero && value == 0 = empty `cut'` Msg "a nonzero scalar coefficient representable in Double"
  | otherwise = return value

-- >>> parseWith (representableScalar False 0) ""
-- Right 0.0

-- Read integer coefficients independently of the machine indices used for basis values.
integerScalar :: Parser Double
integerScalar = do
  n <- natural
  representableScalar (n /= 0) (fromInteger n)

-- >>> parseWith integerScalar "18446744073709551616" == Right (2^64)
-- True

-- Read a nonnegative integer or decimal as a Double.
pNumber :: Parser Double
pNumber = double <|> integerScalar

-- >>> parseWith pNumber "1"
-- Right 1.0
-- >>> parseWith pNumber "0.6"
-- Right 0.6

-- Read a parenthesized negative number.
pNegNumber :: Parser Double
pNegNumber = do
  $(symbol "(")
  $(symbol "-")
  n <- pNumber
  $(symbol ")")
  return ((-1) * n)

-- >>> parseWith pNegNumber "(-2)"
-- Right (-2.0)
-- >>> parseWith pNegNumber "-2"
-- Left "Invalid input!"

-- Read a nonnegative number or a parenthesized negative number.
pAllNumber :: Parser Double
pAllNumber = pNegNumber <|> pNumber

-- >>> parseWith pAllNumber "(-0.8)"
-- Right (-0.8)

-- Read real and imaginary parts in the form (re :+ im).
pComplex :: Parser Scale
pComplex = do
  $(symbol "(")
  real <- pAllNumber
  $(symbol' ":+")
  imag <- pAllNumber
  $(symbol ")")
  return $ real :+ imag

-- >>> parseWith pComplex "(0.6 :+ 0.8)"
-- Right (0.6 :+ 0.8)
-- >>> parseWith pComplex "((-0.8) :+ 0)"
-- Right ((-0.8) :+ 0.0)

-- Round the ratio once so even two very large integers can denote a small coefficient.
pRational :: Parser Double
pRational = do
  num <- natural
  $(symbol "/")
  den <- natural
  if den == 0 then empty else representableScalar (num /= 0) (fromRational (num % den))

-- >>> parseWith pRational "3/5"
-- Right 0.6
-- >>> let huge = '1' : replicate 400 '0'
-- >>> parseWith pRational (huge ++ "/" ++ huge)
-- Right 1.0
-- >>> parseWith pRational "3/0"
-- Left "Invalid input!"

-- A real or rational literal, with an optional minus sign, or a complex literal.
pScale :: Parser Scale
pScale = pComplex <|> ((\r -> r :+ 0) <$> (($(symbol "-") *> (negate <$> pReal)) <|> pReal)) where
  pReal = double <|> pRational <|> integerScalar

-- >>> parseWith pScale "3/5"
-- Right (0.6 :+ 0.0)
-- >>> parseWith pScale "-0.6"
-- Right ((-0.6) :+ 0.0)
-- >>> parseWith pScale "(0 :+ 1)"
-- Right (0.0 :+ 1.0)

-- `s * e` and its sugar `s . e`.
pExpScale :: Parser Exp
pExpScale = do
  scale <- pScale
  $(symbol "*") <|> $(symbol ".")
  e <- pExp
  return $ ExpScale scale e

-- >>> parseWith pExpScale "0.6 * left y"
-- Right (0.6 :+ 0.0) * left y
-- >>> parseWith pExpScale "3/5 . exit 1"
-- Right (0.6 :+ 0.0) * left 1

-- Read a plus sign and the expression added after it.
pExpAdd :: Parser Exp
pExpAdd = $(symbol "+") *> pExp

-- >>> parseWith pExpAdd "+ left y"
-- Right left y

-- Read a minus sign and scale the following expression by -1.
pExpSub :: Parser Exp
pExpSub = do
  $(symbol "-")
  v <- pExp
  return $ ExpScale ((-1.0) :+ 0) v

-- >>> parseWith pExpSub "- left y"
-- Right ((-1.0) :+ 0.0) * left y

-- Read the next added or subtracted expression of a superposition.
pExpAdditive :: Parser Exp
pExpAdditive = pExpAdd <|> pExpSub

-- >>> parseWith pExpAdditive "- 3/5 . back 1"
-- Right ((-1.0) :+ 0.0) * (0.6 :+ 0.0) * right 1

-- The first term of a sum may be negated: - exit 1 + 3/5 . back 1.
pExpFirst :: Parser Exp
pExpFirst = pExp <|> pExpSub

-- >>> parseWith pExpFirst "exit 1"
-- Right left 1
-- >>> parseWith pExpFirst "- exit 1"
-- Right ((-1.0) :+ 0.0) * left 1

-- A sum with brackets, [e1 + e2 - e3]; at least two terms, or it is a list.
pExpPlus :: Parser Exp
pExpPlus = do
  $(symbol "[")
  l <- pExpFirst
  r <- some pExpAdditive
  $(symbol "]")
  return $ ExpPlus (l : r)

-- >>> parseWith pExpPlus "[left y + right y]"
-- Right (left y + right y)
-- >>> parseWith pExpPlus "[left y]"
-- Left "Invalid input!"
-- >>> parseWith pExpPlus "[0.6 * left y + 0.8 * right y]"
-- Right ((0.6 :+ 0.0) * left y + (0.8 :+ 0.0) * right y)

-- A sum without brackets, e1 + e2 - e3, on the right of a clause.
pExpSum :: Parser Exp
pExpSum = do
  l <- pExpFirst
  r <- many pExpAdditive
  return $ if null r then l else ExpPlus (l : r)

-- >>> parseWith pExpSum "exit 1"
-- Right left 1
-- >>> parseWith pExpSum "3/5 . exit 1 + 4/5 . back 1"
-- Right ((0.6 :+ 0.0) * left 1 + (0.8 :+ 0.0) * right 1)
-- >>> parseWith pExpSum "-4/5 . exit 1 + 3/5 . back 1"
-- Right (((-0.8) :+ 0.0) * left 1 + (0.6 :+ 0.0) * right 1)

-- Read a value, local iso application or scalar combination.
pExp :: Parser Exp
pExp = (ExpPlus [] <$ $(keyword "zero")) <|> pExpLet <|> pExpPlus <|> pExpScale <|> pExpVal

-- >>> parseWith pExp "left y"
-- Right left y
-- >>> parseWith pExp "[left y - right y]"
-- Right (left y + ((-1.0) :+ 0.0) * right y)

-- Pattern
-- Assume input syntax has at least 1 variable, otherwise fail
-- Read one value variable as a local argument or result pattern.
pSingleVar :: ParserT PureMode Error Pattern
pSingleVar = PtSingleVar <$> identifier

-- >>> parseWith pSingleVar "x"
-- Right x

-- Read a flat tuple of variable names as a local pattern.
pMultiVars :: ParserT PureMode Error Pattern
pMultiVars = angle (do
  x1 <- identifier
  xs <- some ($(symbol ",") *> identifier)
  return $ PtMultiVar (x1:xs))

-- >>> parseWith pMultiVars "<x, y>"
-- Right <x, y>
-- >>> parseWith pMultiVars "<x,y>"
-- Right <x, y>

-- Read a unit, variable, flat tuple or nested pair as a local pattern.
pPattern :: ParserT PureMode Error Pattern
pPattern = (PtUnit <$ ($(keyword "unit") <|> $(symbol "*"))) <|> pSingleVar <|> pMultiVars <|>
  angle (PtPair <$> pPattern <* $(symbol ",") <*> pPattern)

-- >>> parseWith pPattern "x"
-- Right x
-- >>> parseWith pPattern "<x, y, z>"
-- Right <x, y, z>

-- Iso
-- Read one input pattern and its output expression as a source clause.
pIsoClause :: ParserT PureMode Error (Value, Exp)
pIsoClause = do
  lhs <- pValue
  dArrow
  rhs <- pExpSum
  return (lhs, rhs)

-- >>> parseWith pIsoClause "unit <-> unit"
-- Right (unit,unit)
-- >>> parseWith pIsoClause "exit 0 <-> 3/5 . exit 1 + 4/5 . back 1"
-- Right (left 0,((0.6 :+ 0.0) * left 1 + (0.8 :+ 0.0) * right 1))

-- !! `some` would not work here even for positive cases
-- Read a clause table between braces, including {} for an empty input type.
pIsoValue :: ParserT PureMode Error Iso
pIsoValue = braces $ IsoValue <$> (maybe [] id <$> optional ((:) <$> pIsoClause <*> many ($(symbol ";") *> pIsoClause)))

-- >>> parseWith pIsoValue "{unit <-> unit}"
-- Right {unit <-> unit}
-- >>> parseWith pIsoValue "{}"
-- Right {}
-- >>> parseWith pIsoValue "{ left unit <-> right unit; right unit <-> left unit }"
-- Right {left unit <-> right unit; right unit <-> left unit}

-- Read the name of a source iso.
pIsoVar :: ParserT PureMode Error Iso
pIsoVar = IsoVar <$> identifier

-- >>> parseWith pIsoVar "X"
-- Right X

-- Read an iso lambda with its parameter's input and output types.
pIsoLam :: ParserT PureMode Error Iso
pIsoLam = do
  $(symbol "\\")
  var <- identifier
  dColon'
  $(symbol' "(")
  l <- pBaseType
  dArrow
  r <- pBaseType
  $(symbol' ")")
  arrow
  body <- pIso
  return $ IsoLam var l r body

-- >>> parseWith pIsoLam "\\f :: (Unit <-> Unit) -> f"
-- Right \f :: (Unit <-> Unit) ->f

-- Read a bracketed application of one iso to another iso.
pIsoApp :: ParserT PureMode Error Iso
pIsoApp = brackets (IsoApp <$> pIso <*> pIso)

-- >>> parseWith pIsoApp "[F X]"
-- Right [F X]

-- Read a named iso fixpoint with its boundary types and body.
pIsoFix :: ParserT PureMode Error Iso
pIsoFix = do
  $(keyword "fix")
  var <- identifier
  dColon'
  $(symbol' "(")
  l <- pBaseType
  dArrow
  r <- pBaseType
  $(symbol' ")")
  arrow
  iso <- pIso
  return $ IsoFix var l r iso

-- >>> parseWith pIsoFix "fix f :: (Unit <-> Unit) -> f"
-- Right fix f :: (Unit <-> Unit) ->f

-- Read trace applied to one source iso atom.
pIsoTrace :: ParserT PureMode Error Iso
pIsoTrace = IsoTrace <$> ($(keyword "trace") *> pIsoAtom)

-- >>> parseWith pIsoTrace "trace flipBody"
-- Right trace flipBody

-- `loop { clauses }` is `trace { clauses }`; the type is read off the clauses.
pIsoLoop :: ParserT PureMode Error Iso
pIsoLoop = IsoTrace <$> ($(keyword "loop") *> pIsoValue)

-- >>> parseWith pIsoLoop "loop { exit 0 <-> back 0; back 0 <-> exit 0 }"
-- Right trace {left 0 <-> right 0; right 0 <-> left 0}
-- >>> parseWith pIsoLoop "loop { exit 0 <-> 3/5 . exit 1 + 4/5 . back 1; exit 1 <-> 3/5 . exit 0 + 4/5 . back 0; back 0 <-> -4/5 . exit 1 + 3/5 . back 1; back 1 <-> -4/5 . exit 0 + 3/5 . back 0 }"
-- Right trace {left 0 <-> ((0.6 :+ 0.0) * left 1 + (0.8 :+ 0.0) * right 1); left 1 <-> ((0.6 :+ 0.0) * left 0 + (0.8 :+ 0.0) * right 0); right 0 <-> (((-0.8) :+ 0.0) * left 1 + (0.6 :+ 0.0) * right 1); right 1 <-> (((-0.8) :+ 0.0) * left 0 + (0.6 :+ 0.0) * right 0)}

-- Read source isos in sequence after their sum and tensor parts.
pIso :: ParserT PureMode Error Iso
pIso = do
  first <- pIsoSum
  rest <- many ($(symbol ";") *> pIsoSum)
  return (foldl IsoSeq first rest)

-- Direct sum keeps the two input alternatives distinct.
pIsoSum :: Parser Iso
pIsoSum = do
  f <- pIsoTensor
  rest <- optional (($(symbol "⊕") <|> $(symbol "+")) *> pIsoSum)
  return (maybe f (IsoSum f) rest)

-- Tensor applies one iso to each component of a pair.
pIsoTensor :: Parser Iso
pIsoTensor = do
  f <- pIsoAtom
  rest <- optional (($(symbol "⊗") <|> $(symbol "*")) *> pIsoTensor)
  return (maybe f (IsoTensor f) rest)

-- Read a clause table, bound iso, feedback or dagger before binary operators.
pIsoAtom :: Parser Iso
pIsoAtom = pIsoValue <|> pIsoLam <|> pIsoApp <|> pIsoFix <|> pIsoTrace <|>
  pIsoLoop <|> (IsoDagger <$> ($(keyword "dagger") *> pIsoAtom)) <|>
  pIsoAnnotated <|> ($(symbol "(") *> pIso <* $(symbol ")")) <|> pIsoVar

-- Retain an explicit iso type when the surrounding expression cannot infer it.
pIsoAnnotated :: Parser Iso
pIsoAnnotated = do
  $(symbol "(")
  iso <- pIso
  dColon
  ty <- pMixType
  $(symbol ")")
  case toIsoType ty of
    Right t -> return (IsoAnn iso t)
    Left _ -> empty

-- >>> parseWith pIso "X"
-- Right X
-- >>> parseWith pIso "trace cycle"
-- Right trace cycle

-- Term
-- Read unit as a term.
pTmUnit :: ParserT PureMode Error Term
pTmUnit = TmUnit <$ ($(keyword "unit") <|> $(symbol "*"))

-- >>> parseWith pTmUnit "unit"
-- Right unit

-- Read an integer as a term.
pTmInt :: ParserT PureMode Error Term
pTmInt  = TmInt <$> int

-- >>> parseWith pTmInt "32"
-- Right 32

-- Read the empty list as a term.
pTmEmpty :: ParserT PureMode Error Term
pTmEmpty = TmEmpty <$ $(symbol "[") <* $(symbol "]")

-- >>> parseWith pTmEmpty "[]"
-- Right []

-- Read a value variable as a term.
pTmVar :: ParserT PureMode Error Term
pTmVar  = TmVar <$> identifier

-- >>> parseWith pTmVar "x"
-- Right x

-- Read a left or exit tag around a term.
pTmLInj :: ParserT PureMode Error Term
pTmLInj = TmLInj <$> (($(keyword "left") <|> $(keyword "exit")) *> pTmStart)

-- >>> parseWith pTmLInj "left unit"
-- Right left unit
-- >>> parseWith pTmLInj "exit x"
-- Right left x

-- Read a right or back tag around a term.
pTmRInj :: ParserT PureMode Error Term
pTmRInj = TmRInj <$> (($(keyword "right") <|> $(keyword "back")) *> pTmStart)

-- >>> parseWith pTmRInj "right 32"
-- Right right 32

-- Read comma-separated terms as a right-nested pair.
pTmPair :: ParserT PureMode Error Term
pTmPair = angle (do
  v1 <- pTerm
  vs <- some ($(symbol ",") *> pTerm)
  return $ nestPairs v1 vs) where
  nestPairs v [] = v
  nestPairs v (v':vs') = TmPair v (nestPairs v' vs')

-- >>> parseWith pTmPair "<left x, right 32>"
-- Right <left x, right 32>

-- ^ above are almost identical with pValue
-- Read a source iso applied to a term.
pTmIsoApp :: ParserT PureMode Error Term
pTmIsoApp = TmIsoApp <$> pIso <*> pTerm

-- >>> parseWith pTmIsoApp "X left unit"
-- Right (X left unit)
-- >>> parseWith pTmIsoApp "{left unit <-> right unit; right unit <-> left unit} left unit"
-- Right ({left unit <-> right unit; right unit <-> left unit} left unit)

-- Read a term binding and the term using its result.
pTmLet :: ParserT PureMode Error Term
pTmLet    = do
  $(keyword "let")
  pat <- pPattern
  $(symbol' "=")
  rhs <- pTerm
  $(keyword' "in")
  body <- pTerm
  return $ TmLet pat rhs body

-- >>> parseWith pTmLet "let x = left unit in x"
-- Right let x = left unit in x
-- >>> parseWith pTmLet "let <x, y> = <unit, 32> in y"
-- Right let <x, y> = <unit, 32> in y

-- Read a term grouped by parentheses.
pTmParen :: ParserT PureMode Error Term
pTmParen = parens pTerm

-- >>> parseWith pTmParen "(left unit)"
-- Right left unit

-- left recursive case
-- Read a term, including a list assembled with colons.
pTmStart :: ParserT PureMode Error Term
pTmStart = pListTmColon

-- >>> parseWith pTmStart "1:2:[]"
-- Right 1:[2]

-- Read a term and any following colon-separated list parts.
pListTmColon :: ParserT PureMode Error Term
pListTmColon = do
  tm <- pListTm
  tms <- many ($(symbol ":") *> pTmStart)
  return $ makeColonList tm tms

-- >>> parseWith pListTmColon "1:[]"
-- Right [1]

-- Assemble a term and its following list parts into cons cells.
makeColonList :: Term -> [Term] -> Term
makeColonList tm [] = tm
makeColonList tm (tm':tms) = TmCons tm (makeColonList tm' tms)

-- >>> makeColonList (TmInt 1) []
-- 1
-- >>> makeColonList (TmInt 1) [TmEmpty]
-- [1]

-- Read a bracketed, comma-separated list of terms.
pListTmComma :: ParserT PureMode Error Term
pListTmComma = do
  $(symbol "[")
  tm <- pTerm
  tms <- many ($(symbol ",") *> pTerm)
  $(symbol "]")
  return $ makeCommaList (tm:tms)

-- >>> parseWith pListTmComma "[1, 2]"
-- Right 1:[2]

-- Assemble the terms of a written list, ending with the empty list.
makeCommaList :: [Term] -> Term
makeCommaList [] = TmEmpty
makeCommaList (tm:tms) = TmCons tm (makeCommaList tms)

-- >>> makeCommaList []
-- []
-- >>> makeCommaList [TmInt 1, TmInt 2]
-- 1:[2]

-- Read a term atom, including an application, binding or list.
pListTm :: ParserT PureMode Error Term
pListTm =
  pTmUnit <|>
  pTmEmpty <|>
  pTmInt <|>
  pTmLInj <|>
  pTmRInj <|>
  pTmPair <|>
  pTmIsoApp <|>
  pTmLet <|>
  pTmVar <|>
  pListTmComma <|>
  pTmParen

-- >>> parseWith pListTm "x"
-- Right x
-- >>> parseWith pListTm "X x"
-- Right (X x)

-- Read a term and retain its optional base-type annotation.
pTerm :: ParserT PureMode Error Term
pTerm = do
  first <- pTmLinear <|> pTmStart
  rest <- optional (dColon *> pBaseType)
  case rest of
    Just ty -> return $ TmAnn first ty
    Nothing -> return first

-- Read scalar combinations as terms; [] remains the inherited empty-list value.
pTmLinear :: Parser Term
pTmLinear = (TmPlus [] <$ $(keyword "zero")) <|>
  (TmScale <$> (pScale <* ($(symbol ".") <|> $(symbol "*"))) <*> pTmStart) <|>
  ($(symbol "[") *> (TmPlus <$> ((:) <$> pTerm <*> some ($(symbol "+") *> pTerm))) <* $(symbol "]"))

-- >>> parseWith pTerm "unit"
-- Right unit
-- >>> parseWith pTerm "x :: Qubit"
-- Right x
-- >>> parseWith pTerm "X (left unit)"
-- Right (X left unit)

-- Definitions
-- Read an iso signature after ::, refusing a base type alone.
pDefType :: ParserT PureMode Error (Either IsoType Iso)
pDefType = do
  dColon
  ty <- pMixType
  case toIsoType ty of
    Right ity -> return $ Left ity
    Left msg -> do
      pos <- getPos
      err $ Imprecise pos [Msg msg]

-- >>> parseWith pDefType ":: Qubit <-> Qubit"
-- Right (Left (Unit + Unit) <-> (Unit + Unit))
-- >>> parseWith pDefType ":: Qubit"
-- Left "Imprecise (Pos {unPos = 0}) [Msg \"Parser: Invalid iso type, expect a `<->` or an `->` type, given: (Unit + Unit)\"]"

-- Read the source iso on the right of a definition.
pDefIso :: ParserT PureMode Error (Either IsoType Iso)
pDefIso = do
  $(symbol "=")
  iso <- pIso
  return $ Right iso

-- >>> parseWith pDefIso "= {unit <-> unit}"
-- Right (Right {unit <-> unit})

-- Read a named iso signature or a named iso definition.
pDef :: ParserT PureMode Error (String, Declaration)
pDef = do
  var <- identifier
  val <- (pDefType <|> pDefIso)
  return $ (var, val)

-- >>> parseWith pDef "X :: Qubit <-> Qubit"
-- Right ("X",Left (Unit + Unit) <-> (Unit + Unit))
-- >>> parseWith pDef "X = { 0 <-> 1; 1 <-> 0 }"
-- Right ("X",Right {0 <-> 1; 1 <-> 0})

-- A named round is an ordinary iso. Its one type annotates both ends;
-- the name denotes the open round in every subsequent expression.
pRound :: Parser Declarations
pRound = do
  $(keyword "round")
  name <- identifier
  $(symbol ":")
  ty <- pBaseType
  $(symbol "=")
  iso <- pIsoValue
  pos <- getPos
  let refuse msg = err $ Imprecise pos [Msg (moduleName ++ msg)]
  case parseWith pFlowWord name of
    Right (FlIso _) -> case ty of
      BTySum _ _ | finiteType ty -> return [(name, Left (ITyBase ty ty)), (name, Right iso)]
      _ -> refuse ("a round needs a closed finite sum, given " ++ show ty)
    _ -> refuse ("the combinator syntax already gives " ++ name ++ " a meaning; choose another round name")

-- >>> parseWith pRound "round step : Unit + Unit = {x <-> x}"
-- Right [("step",Left (Unit + Unit) <-> (Unit + Unit)),("step",Right {x <-> x})]

-- The word round is contextual. Old isos named round still parse as before.
pDeclarations :: Parser Declarations
pDeclarations = concat <$> many (pRound <|> ((:[]) <$> pDef))

-- >>> parseWith pDeclarations "round :: Unit <-> Unit round = {x <-> x}"
-- Right [("round",Left Unit <-> Unit),("round",Right {x <-> x})]

-- Program
-- Read a term as the file's final program.
pPgTm :: Parser Program
pPgTm = PgTm <$> pTerm

-- >>> parseWith pPgTm "left unit"
-- Right left unit

-- Read a source iso as the file's final program.
pPgIs :: Parser Program
pPgIs = PgIs <$> pIso

-- >>> parseWith pPgIs "trace cycle"
-- Right trace cycle

-- Read a final program that is either a source iso or a term.
pProg :: Parser Program
pProg = pPgIs <|> pPgTm

-- >>> parseWith pProg "unit"
-- Right unit
-- >>> parseWith pProg "trace cycle"
-- Right trace cycle

-- Read declarations followed by one term or source iso, consuming the file.
pDefsPg :: Parser (Declarations, Program)
pDefsPg = ws *> (do
  decs <- pDeclarations
  pg <- pProg
  return (decs, pg)) <* eof

-- >>> parseWith pDefsPg "unit"
-- Right ([],unit)
-- >>> parseWith pDefsPg "X :: Unit <-> Unit X = {unit <-> unit} (X unit)"
-- Right ([("X",Left Unit <-> Unit),("X",Right {unit <-> unit})],(X unit))
-- >>> parseWith pDefsPg "X :: Unit <-> Unit X = {unit <-> unit} X unit"
-- Left "Invalid input!"

-- Combinator programs: compose isos, allocate inputs and hide outputs.
-- flow   ::= sum (';' sum)*
-- sum    ::= tensor ('+' sum)?
-- tensor ::= atom ('*' tensor)?
-- atom   ::= '(' flow ')' | trace atom | count INT atom | while atom | body NAME
-- | alloc VALUE | succ INT | id | swap | assocl | assocr | dist | factor
-- | unite | uniti | clone | discard | measure | NAME
-- program ::= flow ('on' state)?      state ::= sterm (('+' | '-') sterm)*
-- sterm  ::= scale ('.' | '*') VALUE | VALUE
-- The primitive names are not reserved: they are read as primitives only in a
-- combinator program, where they shadow a definition of the same name.
pFlow :: Parser Flow
pFlow = do
  f <- pFlowSum
  fs <- many ($(symbol ";") *> pFlowSum)
  return $ seqAll f fs where
    seqAll f [] = f
    seqAll f (g:gs) = FlSeq f (seqAll g gs)

-- >>> parseWith pFlow "X"
-- Right X
-- >>> parseWith pFlow "alloc 0 ; X ; measure"
-- Right alloc 0 ; X ; measure
-- >>> parseWith pFlow "X + id ; swap"
-- Right X + id ; swap

-- Read direct-sum alternatives of a combinator program.
pFlowSum :: Parser Flow
pFlowSum = do
  f <- pFlowTensor
  rest <- optional (($(symbol "+") <|> $(symbol "⊕")) *> pFlowSum)
  return $ maybe f (FlSum f) rest

-- >>> parseWith pFlowSum "X + id"
-- Right X + id

-- Read tensor factors of a combinator program.
pFlowTensor :: Parser Flow
pFlowTensor = do
  f <- pFlowAtom
  rest <- optional (($(symbol "*") <|> $(symbol "⊗")) *> pFlowTensor)
  return $ maybe f (FlTensor f) rest

-- >>> parseWith pFlowTensor "X * X"
-- Right X * X

-- Read one combinator, grouping a program or connecting feedback.
pFlowAtom :: Parser Flow
pFlowAtom =
  (FlSource <$> pIsoAnnotated) <|>
  parens pFlow <|>
  (FlSource <$> pIsoValue) <|>
  (FlTrace <$> ($(keyword "trace") *> pFlowAtom)) <|>
  (FlDagger <$> ($(keyword "dagger") *> pFlowAtom)) <|>
  pFlowWord

-- >>> parseWith pFlowAtom "(X ; X)"
-- Right X ; X
-- >>> parseWith pFlowAtom "trace swap"
-- Right trace swap

-- A combinator word: a primitive, a loop former, or the name of an iso.
pFlowWord :: Parser Flow
pFlowWord = do
  name <- identifier
  case name of
    "count" -> FlCount <$> int <*> pFlowAtom
    "while" -> FlWhile <$> pFlowAtom
    "arr" -> FlArr <$> pFlowAtom
    "lift" -> FlLift <$> pFlowAtom
    "hide" -> FlHide <$> pFlowAtom
    "body" -> FlBody <$> identifier
    "alloc" -> FlPrim . PAlloc <$> pValStart
    "succ" -> FlPrim . PSucc <$> int
    "on" -> empty
    _ -> return $ maybe (FlIso name) FlPrim (lookup name flowPrims)

-- >>> parseWith pFlowWord "X"
-- Right X
-- >>> parseWith pFlowWord "clone"
-- Right clone
-- >>> parseWith pFlowWord "on"
-- Left "Invalid input!"
-- >>> parseWith pFlowWord "while flip"
-- Right while flip
-- >>> parseWith pFlowWord "count 8 rus"
-- Right count 8 rus

-- The written names of structural maps, basis copying, discard and measurement.
flowPrims :: [(String, Prim)]
flowPrims =
  [("id", PId), ("swap", PSwap), ("assocl", PAssocL), ("assocr", PAssocR),
   ("dist", PDist), ("factor", PFactor), ("unite", PUnitE), ("uniti", PUnitI),
   ("clone", PClone), ("discard", PDiscard), ("measure", PMeasure)]

-- >>> lookup "clone" flowPrims
-- Just clone
-- >>> map fst flowPrims
-- ["id","swap","assocl","assocr","dist","factor","unite","uniti","clone","discard","measure"]

-- Read a supplied input as a linear combination of closed values.
pState :: Parser [(Scale, Value)]
pState = do
  t <- pStateTerm
  ts <- many (($(symbol "+") *> pStateTerm) <|>
              ($(symbol "-") *> ((\(c, v) -> (negate c, v)) <$> pStateTerm)))
  return (t:ts)

-- >>> parseWith pState "0"
-- Right [(1.0 :+ 0.0,0)]
-- >>> parseWith pState "3/5 . 0 + 4/5 . 1"
-- Right [(0.6 :+ 0.0,0),(0.8 :+ 0.0,1)]
-- >>> parseWith pState "0.6 * 0 - 0.8 * 1"
-- Right [(0.6 :+ 0.0,0),((-0.8) :+ (-0.0),1)]

-- Read one closed input value and its optional scalar coefficient.
pStateTerm :: Parser (Scale, Value)
pStateTerm =
  ((,) <$> (pScale <* ($(symbol ".") <|> $(symbol "*"))) <*> pValStart) <|>
  ((,) 1 <$> pValStart)

-- >>> parseWith pStateTerm "1"
-- Right (1.0 :+ 0.0,1)
-- >>> parseWith pStateTerm "3/5 . 0"
-- Right (0.6 :+ 0.0,0)

-- Read a combinator program and an optional input after on.
pFloorProg :: Parser FloorProgram
pFloorProg = do
  f <- pFlow
  st <- optional ($(keyword "on") *> pState)
  return $ FloorProgram f st

-- >>> parseWith pFloorProg "X"
-- Right (FloorProgram X Nothing)
-- >>> parseWith pFloorProg "while flip on 0"
-- Right (FloorProgram while flip (Just [(1.0 :+ 0.0,0)]))

-- Read declarations followed by a combinator program, consuming the file.
pDefsFloor :: Parser (Declarations, FloorProgram)
pDefsFloor = ws *> (do
  decs <- pDeclarations
  pg <- pFloorProg
  return (decs, pg)) <* eof

-- >>> parseWith pDefsFloor "X :: Qubit <-> Qubit X = { 0 <-> 1; 1 <-> 0 } X on 0"
-- Right ([("X",Left (Unit + Unit) <-> (Unit + Unit)),("X",Right {0 <-> 1; 1 <-> 0})],FloorProgram X (Just [(1.0 :+ 0.0,0)]))

-- Running a parser
-- | A parser run on the whole of a text: what it reads, or a refusal (text left over after
-- what it read, no reading at all, or a parse error with its position).
parseWith :: Parser a -> String -> Syntax.Result a
parseWith p str =
  case runParser p (strToUtf8 str) of
    OK ast rest ->
      if rest == B.empty
      then return ast
      else Left $ "Incomplete input:\n" ++ str
    Fail -> Left "Invalid input!"
    Err msg -> Left $ show msg

-- >>> parseWith pBTyUnit "Unit"
-- Right Unit
-- >>> parseWith pBTyUnit "Unit Unit"
-- Left "Incomplete input:\nUnit Unit"
-- >>> parseWith pBTyUnit "Int"
-- Left "Invalid input!"

-- | The declarations and the flow program of a file for `iso-exe run`.
parseDefsFloor :: String -> Syntax.Result (Declarations, FloorProgram)
parseDefsFloor = parseWith pDefsFloor

-- >>> parseDefsFloor ""
-- Left "Invalid input!"
-- >>> readFile "examples/guard-round.iso" >>= print . parseDefsFloor
-- Right ([("guardRound",Left (Unit + Unit) <-> (Unit + Unit)),("guardRound",Right {left unit <-> ((0.6 :+ 0.0) * left unit + (0.8 :+ 0.0) * right unit); right unit <-> (((-0.8) :+ 0.0) * left unit + (0.6 :+ 0.0) * right unit)})],FloorProgram trace guardRound (Just [(1.0 :+ 0.0,unit)]))

-- | The declarations and the program of a file.
parseDefsPg :: String -> Syntax.Result (Declarations, Program)
parseDefsPg = parseWith pDefsPg

-- >>> parseDefsPg "unit"
-- Right ([],unit)
-- >>> readFile "examples/loops/clauses/cycle.iso" >>= print . parseDefsPg
-- Right ([("cycle",Left ((Unit + Unit) + (Unit + Unit)) <-> ((Unit + Unit) + (Unit + Unit))),("cycle",Right {left left unit <-> right left unit; right left unit <-> left right unit; left right unit <-> left left unit; right right unit <-> right right unit})],trace cycle)
