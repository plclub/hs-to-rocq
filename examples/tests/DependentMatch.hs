module DependentMatch where

-- The definitions below are replaced by dependent matches in DependentMatch/edits;
-- the Haskell only gives them a place in the module.

-- A global named like the binder that the dependent match in `capture` reuses.
x :: Bool
x = True

capture :: Bool -> Bool
capture b = b

singleAs :: () -> Int
singleAs _ = 0

singleIn :: () -> Int
singleIn _ = 0

predOf :: Int -> Int
predOf n = n
