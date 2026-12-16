{-# LANGUAGE DataKinds      #-}
{-# LANGUAGE KindSignatures #-}

-- A kind signature naming a promoted type is kept on the parameter, with no
-- `data kinds` edit (#241), and the kind's type is declared first.
module PhantomKind where

data Price (c :: Unit) = MkPrice Bool

data Unit = MkUnit Bool

priced :: Price c -> Bool
priced (MkPrice b) = b
