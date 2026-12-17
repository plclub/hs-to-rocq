Require Import Parkour.Symbol Choreography.Network Choreography.Choreo2.
Require Control.Monad.Trans.Reader.

Definition runner {m p X} (c : Choreo m p X) (sid : SessionId) :=
  Control.Monad.Trans.Reader.runReaderT
    (unEpp (epp c (@MkSSymbol p))) sid.
