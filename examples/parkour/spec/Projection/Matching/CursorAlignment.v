From ITree Require Import ITree.
From ParkourTheories Require Import Semantics.LocalEffects
  Choreography.Occurrences Choreography.RoleSteps Network.Endpoints
  Projection.SessionPaths.
Require Import Parkour.Symbol Control.Monad.Tree Choreography.Network.
Require Choreography.Choreo2.
Import Choreography.Choreo2 (Choreo, At, unAt, Comm, Cond).

(* A concrete, finite administrative fragment. In particular Exec, Send and
   Recv cannot be hidden here, even if a surrounding continuation ignores them.
   *)
Section Alignment.
Context {M E : Type -> Type} {Store : Type}.
Variable model : local_model M E Symbol Store.

Inductive administrative : forall X, @control M E X -> X -> Prop :=
| AdminPure X (x : X) : administrative X (CPure x) x
| AdminBind X Y t (k : X -> @control M E Y) x y :
    administrative X t x -> administrative Y (k x) y ->
    administrative Y (CBind t k) y
| AdminApp X Y f t (g : X -> Y) x :
    administrative (X -> Y) f g -> administrative X t x ->
    administrative Y (CApp f t) (g x).

(* The session is an index of code, not an approximation of its occurrence.
   App changes both indices; Bind and choice change only the source occurrence.
   Every continuation below is the actual source/target continuation. *)
Variable root_session : SessionId.

Inductive aligned (p : Symbol) :
    forall X, @cursor M E p X -> @control M E X -> Type :=
| AlignReturned X (x : X) n :
    administrative X n x -> aligned p X (Returned x) n
| AlignSilent X t u n :
    silent model X t u -> aligned p X u n -> aligned p X t n
| AlignSeq X Y o t n (k : X -> Choreo M p Y) j :
    aligned p X t n ->
    (forall x, aligned p Y (Code (child o BindBody) (k x)) (j x)) ->
    aligned p Y (Seq o t k) (CBind n j)
| AlignFork X Y f t nf nt :
    aligned p (X -> Y) f nf -> aligned p X t nt ->
    aligned p Y (Fork f t) (CApp nf nt)
| AlignAdministrative X Y (c : @cursor M E p Y) n
    (k : X -> @control M E Y) x :
    administrative X n x -> aligned p Y c (k x) ->
    aligned p Y c (CBind n k)
| AlignExec X o (e : M X) :
    aligned p (At X p p)
      (RoleSteps.Local o (interpret_local _ _ _ _ model X e))
      (CBind (CPerf (Exec e)) (fun x => CPure (here_at x)))
| AlignLocal X o (t : itree E X) :
    aligned p (At X p p) (RoleSteps.Local o t)
      (CBind (CLocal t) (fun x => CPure (here_at x)))
| AlignSend X d o sh rd kl kd v (neq : d <> p) :
    aligned p (At X d p)
      (Code o (Perf (@Comm M p X p d sh rd kl kd MkSSymbol v MkSSymbol)))
      (CBind (CPure (session_at o root_session)) (fun tag =>
        CApp (CBind (CPerf (@Send M X sh tag (unAt v eq_refl) d))
                   (fun _ => CPure (fun z : At X d p => z)))
             (CPure (off_at neq))))
| AlignReceive X l o sh rd kl kd v (neq : l <> p) :
    aligned p (At X p p)
      (Code o (Perf (@Comm M p X l p sh rd kl kd MkSSymbol v MkSSymbol)))
      (CBind (CPure (session_at o root_session)) (fun tag =>
        CBind (CPerf (@Recv M X rd tag l))
              (fun x => CPure (here_at x))))
| AlignAnnounce X Y o sh rd kl v (k : X -> Choreo M p Y) j :
    (forall x, aligned p Y (Code (child o ChoiceBody) (k x)) (j x)) ->
    aligned p Y
      (Code o (Perf (@Cond M p X p Y sh rd kl MkSSymbol v k)))
      (CBind (CBind (CPure (session_at o root_session))
                   (fun tag => CPerf (@BCast M X sh tag (unAt v eq_refl))))
             (fun _ => j (unAt v eq_refl)))
| AlignHear X Y l o sh rd kl v (k : X -> Choreo M p Y)
    (neq : l <> p) j :
    (forall x, aligned p Y (Code (child o ChoiceBody) (k x)) (j x)) ->
    aligned p Y
      (Code o (Perf (@Cond M p X l Y sh rd kl MkSSymbol v k)))
      (CBind (CBind (CPure (session_at o root_session))
                   (fun tag => CPerf (@Recv M X rd tag l))) j).

End Alignment.
