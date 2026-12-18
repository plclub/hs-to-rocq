module RewriteShadow where

-- `pick` is rewritten in RewriteShadow/edits by a rule whose right-hand side
-- binds the rule's pattern variable again.
pick :: Bool -> Bool
pick b = b

use :: Bool -> Bool
use b = pick b
