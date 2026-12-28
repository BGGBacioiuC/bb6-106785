(* Optional transport into BusyCoq's six-state statement. The two
   transition tables must agree at every defined step of the source.
   An extension at an unused, undefined instruction is harmless. *)
From Coq Require Import Lists.List Lia.
From BusyCoq Require Export Individual62 Enumerate62Proof.
Require Export Code.
Local Close Scope sym_scope.
Local Open Scope nat_scope.
Import ListNotations.

Module BE := Enumerate62Proof.Enumerate62Proof.
Module BI := BE.I.

Definition state6 (q:nat) : BB62.Q :=
  match q with
  | 0 => A | 1 => B | 2 => C | 3 => D | 4 => E | _ => F
  end.
Definition symbol6 (b:bool) : BB62.Sym := if b then S1 else S0.
Definition dir6 (d:Pumping.Direction) : TM.dir :=
  match d with Pumping.L => TM.L | Pumping.R => TM.R end.

Fixpoint side6 (s:Tape.Side) : Stream BB62.Sym :=
  match s with
  | [] => const S0
  | b::t => Cons (symbol6 b) (side6 t)
  end.

Lemma put6 b s : side6 (Tape.put b s) = Cons (symbol6 b) (side6 s).
Proof.
  destruct b,s; try reflexivity. apply const_unfold.
Qed.

Definition embed6 (c:Tape.Config) : BB62.Q * BI.tape :=
  (state6 (Tape.control c),
   (side6 (Tape.lhs c), symbol6 (Tape.top (Tape.rhs c)),
    side6 (Tape.pop (Tape.rhs c)))).

Definition compatible6 (m:Tape.Table) (u:BI.TM) :=
  forall q b, q<6 ->
  match m q b with
  | None => True
  | Some (j,a,d) =>
      j<6 /\ u (state6 q,symbol6 b) = Some (symbol6 a,dir6 d,state6 j)
  end.

Lemma move6 m u c c' :
  compatible6 m u -> Tape.control c < 6 -> Tape.move m c = Some c' ->
  Tape.control c' < 6 /\ BI.step_c u (embed6 c) = Some (embed6 c').
Proof.
  destruct c as [q l r]. intros H Q T.
  specialize (H q (Tape.top r) Q).
  unfold Tape.move in T. cbn [Tape.control Tape.lhs Tape.rhs] in T.
  destruct (m q (Tape.top r)) as [[[j a] d]|]; [|discriminate].
  destruct H as [J D0].
  destruct d; inversion T; subst; split; try exact J;
    unfold embed6, BI.step_c; cbn [Tape.atL Tape.control Tape.lhs Tape.rhs];
    rewrite D0.
  - rewrite Tape.top_put, Tape.pop_put, put6. destruct l; reflexivity.
  - rewrite put6. destruct (Tape.pop r); reflexivity.
Qed.

Lemma run6 m u n c c' :
  compatible6 m u -> Tape.control c < 6 -> Tape.run m n c = Some c' ->
  Tape.control c' < 6 /\ BI.multistep_c u n (embed6 c) = Some (embed6 c').
Proof.
  induction n in c |- *; intros H Q T.
  - inversion T. subst. auto.
  - cbn [Tape.run] in T. destruct (Tape.move m c) as [z|] eqn:Z; [|discriminate].
    destruct (move6 _ _ _ _ H Q Z) as [K W].
    cbn [BI.multistep_c]. rewrite W. exact (IHn z H K T).
Qed.

Theorem transport6 m u :
  compatible6 m u -> ~ Tape.halts m -> ~ BI.halts u BI.c0.
Proof.
  intros H N (n & z & T & Stop).
  destruct (Tape.run m n Tape.blank) as [c|] eqn:C.
  2: { apply N. now exists n. }
  destruct (run6 m u n Tape.blank c H ltac:(cbv;lia) C) as [Q R0].
  apply BI.multistep_c_spec in T.
  change (BI.multistep_c u n (embed6 Tape.blank) = Some z) in T.
  rewrite R0 in T. inversion T. subst z.
  destruct (Tape.move m c) as [d|] eqn:D0.
  - destruct (move6 m u c d H Q D0) as [_ W].
    unfold BI.halted, embed6 in Stop. unfold BI.step_c, embed6 in W.
    rewrite Stop in W. discriminate.
  - apply N. exists (n+1). rewrite Tape.run_add, C. cbn [Tape.run].
    now rewrite D0.
Qed.

Theorem cover6 u : ~ BI.halts u BI.c0 -> BE.subtree_known u.
Proof.
  intros H v V. right.
  exact (Individual62.Enumerate.child_nonhalt v u BI.c0 V H).
Qed.

Print Assumptions transport6.
Print Assumptions cover6.
