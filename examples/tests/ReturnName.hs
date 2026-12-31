module ReturnName where

k :: Bool -> Bool
k = not

use :: Bool -> Bool
use b = k b
