From Stdlib Require Import Lists.List.
Require Import Choreography.Network Parkour.Codec.
From ParkourTheories.Semantics Require Import LocalEffects.
From ParkourTheories.Network Require Import Mailboxes Endpoints.
Import ListNotations.

Section Machine.
Context {M E : Type -> Type} {Store : Type}.
Variable model : local_model M E role Store.

(* Necessary conditions used for negative scheduling tests. They do not
   define the operational relation, and grant no step by themselves. *)
Fixpoint return_shape {A} (t : @control M E A) : Prop :=
  match t with
  | CPure _ => True
  | CPerf e =>
      match e with
      | Exec e => exists x, local_return (interpret_local _ _ _ _ model _ e) x
      | _ => False
      end
  | CLocal t => exists x, local_return t x
  | CBind u _ => return_shape u
  | CApp f x => return_shape f /\ return_shape x
  end.

Fixpoint possible {A} (p : role) (t : @control M E A)
    (q : queues) (s : Store) : Prop :=
  match t with
  | CPure _ => False
  | CPerf e =>
      match e with
      | @Recv _ X rd sid sender =>
          exists w ws (x : X),
            q (sender,p,sid) = w :: ws /\ @read X rd w = Some x
      | Exec e => exists a t' s',
          local_step (reply_local _ _ _ _ model) p
            (interpret_local _ _ _ _ model _ e) s a t' s'
      | _ => True
      end
  | CLocal t => exists a t' s',
      local_step (reply_local _ _ _ _ model) p t s a t' s'
  | CBind u k =>
      possible p u q s \/ exists x, returns model _ u x /\ possible p (k x) q s
  | CApp f x => possible p f q s \/ possible p x q s
  end.

Definition endpoint_possible (q : queues) (s : Store)
    (e : @endpoint M E) : Prop :=
  match e with @Endpoint _ _ _ p t => possible p t q s end.

Fixpoint endpoints_possible (q : queues) (s : Store)
    (es : list (@endpoint M E)) : Prop :=
  match es with
  | [] => False
  | e :: rest => endpoint_possible q s e \/ endpoints_possible q s rest
  end.

End Machine.
