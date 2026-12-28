(* The local head can use only the explicit cells between two cuts.
   A cutoff ends the current operation before reading the other side. *)
From Coq Require Import Bool Arith Lia List NArith.
Require Import Code Stream299 Reach299 Frames299.
Import ListNotations StreamFrame.
Open Scope list_scope.

Module Crossing.
Inductive Stop := Out (d:Direction) (q:nat) (bytes:Side) (time:nat).
(* time counts down to zero to choose the next compression boundary.
   The proof works for every starting and ending time. *)
Fixpoint cross fuel time d q (l r:Side) : option Stop :=
 match fuel with O=>None | S f =>
  match d with
  | L => match l with
    | [] => Some (Out L q r time)
    | x::xs => match tab q x with
      | Some (p,b,L) => cross f (pred time) L p xs (b::r)
      | Some (p,b,R) => cross f (pred time) R p (b::xs) r
      | None => None end end
  | R => match r with
    | [] => Some (Out R q l time)
    | x::xs => match tab q x with
      | Some (p,b,L) => cross f (pred time) L p l (b::xs)
      | Some (p,b,R) => cross f (pred time) R p (b::l) xs
      | None => None end end
  end end.
Definition final d q x a b :=
 match d with L => atL q a (putall x b) | R => atR q (putall x a) b end.
Lemma combine c d e : reach tm299 c d -> reach tm299 d e -> reach tm299 c e.
Proof. intros (i&I) (j&J). exists (i+j). now rewrite run_add,I. Qed.
Lemma one c d e : move tm299 c = Some d -> reach tm299 d e -> reach tm299 c e.
Proof. intros M (i&I). exists (S i). cbn [run]. now rewrite M. Qed.
Lemma cross_ok fuel t u d q l r e p x a b :
 cross fuel t d q l r = Some (Out e p x u) ->
 reach tm299 (orient d q (putall l a) (putall r b)) (final e p x a b).
Proof.
 induction fuel as [|f IH] in t,d,q,l,r|-*; [discriminate|].
 destruct d.
 - destruct l as [|h rest].
   + cbn [cross]. intros H. inversion H;subst. now exists 0.
   + cbn [cross]. destruct (tab q h) as [[[z y] []]|] eqn:M;try discriminate;
     intro T;rewrite tab_ok in M; eapply one; [|eapply IH;exact T | | eapply IH;exact T];
     cbn [orient]; rewrite put_cons;
     rewrite readL;unfold flip;rewrite M;reflexivity.
 - destruct r as [|h rest].
   + cbn [cross]. intro H. inversion H;subst. now exists 0.
   + cbn [cross]. destruct (tab q h) as [[[z y] []]|] eqn:M;try discriminate;
     intro T;rewrite tab_ok in M; eapply one; [|eapply IH;exact T | |eapply IH;exact T];
     cbn [orient]; rewrite put_cons;
     rewrite readR,M;reflexivity.
Qed.
End Crossing.
