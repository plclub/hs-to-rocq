module SameName where

-- Translated as Public (see SameName/edits). The constructor needs the rename
-- edit that the translator suggests, which names it by its Haskell module.
data Box = Box Bool

unbox :: Box -> Bool
unbox (Box b) = b
