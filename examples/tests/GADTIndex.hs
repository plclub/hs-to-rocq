{-# LANGUAGE GADTs #-}

-- Values of an indexed GADT can be constructed (#238): a constructor whose
-- result type fixes the index gets no binder for it, one that mentions the
-- index keeps it.
module GADTIndex where

data Opened
data Closed

data Door s where
  MkOpen   :: Door Opened
  MkClosed :: Door Closed
  Relabel  :: Door s -> Door s

openDoor :: Door Opened
openDoor = MkOpen

closedDoor :: Door Closed
closedDoor = Relabel MkClosed
