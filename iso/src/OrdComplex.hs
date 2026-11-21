-- | Order complex scalars by real part, then by imaginary part,
-- so expressions can serve as map keys.

{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE PatternSynonyms #-}
module OrdComplex (module OrdComplex) where

import Data.Complex as C
import Data.Semiring (Semiring)

newtype OrdComplex a = OrdComplex (C.Complex a)
  deriving newtype (Show, Num, Fractional, Floating, Semiring)
  deriving stock (Eq)
instance (Ord a) => Ord (OrdComplex a) where
  -- Sort by real part first, using the imaginary part to break a tie.
  compare (OrdComplex (r1 C.:+ i1)) (OrdComplex (r2 C.:+ i2)) =
    compare (r1, i1) (r2, i2)

-- >>> 0.6 OrdComplex.:+ 0.8
-- 0.6 :+ 0.8
-- >>> compare (1 OrdComplex.:+ 5) (2 OrdComplex.:+ 0 :: OrdComplex Double)
-- LT
-- >>> compare (1 OrdComplex.:+ 5) (1 OrdComplex.:+ 0 :: OrdComplex Double)
-- GT
-- >>> Data.List.sort [1 OrdComplex.:+ 1, 0 OrdComplex.:+ 2, 1 OrdComplex.:+ 0 :: OrdComplex Double]
-- [0.0 :+ 2.0,1.0 :+ 0.0,1.0 :+ 1.0]

-- Build or inspect a scale through its real and imaginary components.
pattern (:+) :: a -> a -> OrdComplex a
pattern r :+ i <- OrdComplex (r C.:+ i) where
  r :+ i = OrdComplex (r C.:+ i)

infix 6 :+

-- >>> case 0.6 OrdComplex.:+ 0.8 of r OrdComplex.:+ i -> (r, i)
-- (0.6,0.8)

-- | The Data.Complex number inside, for the code that computes with Data.Complex (Floor).
toComplex :: OrdComplex a -> C.Complex a
toComplex (OrdComplex c) = c

-- >>> toComplex (0.6 OrdComplex.:+ 0.8)
-- 0.6 :+ 0.8

-- Return the real component of an amplitude.
realPart :: OrdComplex a -> a
realPart (OrdComplex c) = C.realPart c

-- >>> OrdComplex.realPart (0.6 OrdComplex.:+ 0.8)
-- 0.6

-- Return the imaginary component of an amplitude.
imagPart :: OrdComplex a -> a
imagPart (OrdComplex c) = C.imagPart c

-- >>> OrdComplex.imagPart (0.6 OrdComplex.:+ 0.8)
-- 0.8

-- Basic Functions
-- Conjugate an amplitude by negating its imaginary component.
conjugate :: (Num a) => OrdComplex a -> OrdComplex a
conjugate (OrdComplex c) = OrdComplex (C.conjugate c)

-- >>> OrdComplex.conjugate (0.6 OrdComplex.:+ 0.8)
-- 0.6 :+ (-0.8)

-- Functions requiring RealFloat
-- Return the nonnegative modulus of an amplitude.
magnitude :: (RealFloat a) => OrdComplex a -> a
magnitude (OrdComplex c) = C.magnitude c

-- >>> OrdComplex.magnitude (3 OrdComplex.:+ 4)
-- 5.0
-- >>> OrdComplex.magnitude (0.6 OrdComplex.:+ 0.8)
-- 1.0

-- Return the argument of an amplitude in radians.
phase :: (RealFloat a) => OrdComplex a -> a
phase (OrdComplex c) = C.phase c

-- >>> OrdComplex.phase (1 OrdComplex.:+ 0)
-- 0.0
-- >>> OrdComplex.phase (0 OrdComplex.:+ 1)
-- 1.5707963267948966
-- >>> OrdComplex.phase ((-1) OrdComplex.:+ 0)
-- 3.141592653589793

-- Return an amplitude's modulus together with its argument in radians.
polar :: (RealFloat a) => OrdComplex a -> (a, a)
polar (OrdComplex c) = C.polar c

-- >>> OrdComplex.polar (3 OrdComplex.:+ 4)
-- (5.0,0.9272952180016122)

-- Form cos theta + i sin theta from an angle in radians.
cis :: (RealFloat a) => a -> OrdComplex a
cis theta = OrdComplex (C.cis theta)

-- >>> OrdComplex.cis 0
-- 1.0 :+ 0.0
-- >>> OrdComplex.cis pi
-- (-1.0) :+ 1.2246467991473532e-16
