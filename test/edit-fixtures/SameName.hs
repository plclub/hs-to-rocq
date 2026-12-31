module SameName where

data Box = Box Bool

unbox :: Box -> Bool
unbox (Box b) = b
