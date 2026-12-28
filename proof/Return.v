(* Machine-independent verification of a proposed return.

   The policy is an untrusted hint. Every event checks a finite left
   excursion and justifies its right response. No statistics from the
   search (including its step counts and hashes) are hypotheses here. *)
From Coq Require Import Bool Arith List Lia.
Require Import Rules Tape.
Import ListNotations.
Set Implicit Arguments.

Record Frame := frame {
  state : nat;
  stack : Side;                       (* nearest first, including the head *)
  front : Side;
  count : nat
}.

Inductive Action :=
| Bulk (r : Rule) (c : Cert)           (* validated crossing histories *)
| Once (newfront : Side) (blocks : nat) (padding : nat)
| Peel                                 (* shift the cut by one cell *)
| Fail.
Definition Policy := nat -> Side -> nat -> Action.

Section Sound.
Variable m : Table.
Variable unit tail : Side.
Variable policy : Policy.
Variable fuel : nat.
Definition word a k := a ++ copies k unit ++ tail.
Definition wall a k := putall (word a k) [].
Definition before_event f t i :=
  atL (state f) (putall (stack f) t) (wall (front f) (count f + i)).
Definition at_wall f t i :=
  atR (state f) (putall (stack f) t) (wall (front f) (count f + i)).

Definition use_bulk f r c : option Frame :=
  if Nat.eqb (state f) (q r) && bits_eq (front f) (cap r) &&
     Nat.leb (guard r) (count f) && check_rule m unit tail r c
  then Some (frame (next r) (stack f) (newcap r) (out r + (count f - guard r)))
  else None.

Lemma unpad a k b :
  putall (a ++ copies k unit ++ tail ++ repeat false b) [] = wall a k.
Proof. unfold wall,word. now rewrite !put_app, pad_zero. Qed.

Lemma bulk_ok f r c g :
  use_bulk f r c = Some g ->
  forall t i, reach m (at_wall f t i) (before_event g t i).
Proof.
  unfold use_bulk. destruct (_ && _) eqn:A; [|discriminate].
  rewrite !andb_true_iff,Nat.eqb_eq,Nat.leb_le in A.
  destruct A as [[[E B] G] C]. apply bits_eq_sound in B.
  intro X. inversion X; subst g. intros t i.
  destruct (check_rule_sound m unit tail r c C (count f - guard r + i)) as [n [_ H]].
  pose proof (enterR (split_walk H) (putall (stack f) t) []) as R.
  rewrite !unpad in R.
  unfold at_wall,before_event. cbn [state stack front count].
  rewrite E,B. replace (guard r + (count f - guard r + i)) with (count f + i) in R by lia.
  rewrite <- Nat.add_assoc. now exists n.
Qed.

Definition use_once f a k b : option Frame :=
  match walk m fuel [] (state f) (word (front f) (count f) ++ repeat false b) with
  | Some (s,w) =>
      if bits_eq (putall w []) (wall a k)
      then Some (frame s (stack f) a k) else None
  | None => None end.

Lemma once_ok f a k b g :
  use_once f a k b = Some g ->
  forall t, reach m (at_wall f t 0) (before_event g t 0).
Proof.
  unfold use_once. destruct (walk _ _ _ _ _) as [[s w]|] eqn:H; [|discriminate].
  destruct (bits_eq _ _) eqn:B; [|discriminate].
  apply bits_eq_sound in B. apply call_sound in H. destruct H as [n H].
  intro X. inversion X; subst g. intro t.
  pose proof (enterR H (putall (stack f) t) []) as R.
  rewrite put_app,pad_zero,B in R.
  unfold at_wall,before_event. cbn [state stack front count]. rewrite !Nat.add_0_r.
  now exists n.
Qed.

Definition peel (grow:bool) f :=
  let push x a k := Some (frame (state f) (x::stack f) a k) in
  match front f with
  | x::xs => push x xs (count f)
  | [] => match count f, unit with
          | S k,x::xs => push x xs k
          | 0,_ => if grow then None else
                     match tail with [] => push false [] 0 | _ => None end
          | _,_ => None end
  end.

Definition valid_extra (grow:bool) i := grow = false -> i=0.

Lemma peel_ok grow f g :
  peel grow f = Some g ->
  forall t i, valid_extra grow i -> at_wall f t i = before_event g t i.
Proof.
  intros H t i V. destruct f as [s xs a k]. unfold peel in H.
  unfold at_wall,before_event,wall,word. cbn [state stack front count] in *.
  destruct a as [|x a].
  - destruct k as [|k].
    + destruct grow; [discriminate|]. specialize (V eq_refl). subst i.
      destruct tail; [|discriminate]. inversion H; subst g.
      cbn [state stack front count]. unfold atL. rewrite put_cons, pop_put, top_put. reflexivity.
    + destruct unit as [|x u]; [discriminate|]. inversion H; subst g.
      cbn [state stack front count]. unfold atL. rewrite put_cons,pop_put,top_put.
      cbn [Nat.add copies app]. now rewrite <- app_assoc.
  - inversion H; subst g. cbn [state stack front count]. unfold atL.
    rewrite put_cons,pop_put,top_put. reflexivity.
Qed.

Definition respond (grow:bool) f :=
  match policy (state f) (front f) (count f) with
  | Bulk r c => use_bulk f r c
  | Once a k b => if grow then None else use_once f a k b
  | Peel => peel grow f
  | Fail => None
  end.
Lemma respond_ok grow f g :
  respond grow f = Some g ->
  forall t i, valid_extra grow i -> reach m (at_wall f t i) (before_event g t i).
Proof.
  unfold respond. destruct (policy _ _ _) as [r c|a k b| |]; try discriminate.
  - intros A t i _. now apply (bulk_ok _ _ _ A).
  - destruct grow; [discriminate|]. intros A t i V.
    specialize (V eq_refl). subst. now apply (once_ok _ _ _ _ A).
  - intros A t i V. rewrite (@peel_ok grow f g A t i V). now exists 0.
Qed.

Definition event grow f :=
  match walk (flip m) fuel [] (state f) (stack f) with
  | None => None
  | Some (s,w) => respond grow (frame s w (front f) (count f))
  end.
Lemma event_ok grow f g :
  event grow f = Some g ->
  forall t i, valid_extra grow i ->
    progress m (before_event f t i) (before_event g t i).
Proof.
  unfold event. destruct (walk _ _ _ _ _) as [[s w]|] eqn:H; [|discriminate].
  apply call_sound in H. destruct H as [n C].
  intros X t i V. pose proof (@respond_ok grow _ g X t i V) as B.
  eapply join; [|exact B].
  pose proof (call_pos C). destruct n; [lia|].
  exists n. exact (enterL C t (wall (front f) (count f+i))).
Qed.

Fixpoint many grow n f :=
  match n with
  | O => Some f
  | S k => match event grow f with
           | Some g => many grow k g | None => None end
  end.
Lemma many_ok grow n f g :
  many grow n f = Some g ->
  forall t i, valid_extra grow i ->
    reach m (before_event f t i) (before_event g t i).
Proof.
  induction n in f |- *; cbn [many].
  - intros E t i _. inversion E. now exists 0.
  - destruct (event grow f) as [z|] eqn:E; [|discriminate].
    intros X t i V. apply forget.
    exact (join (@event_ok grow f z E t i V) (IHn z X t i V)).
Qed.
Lemma many_positive grow n f g :
  many grow (S n) f = Some g ->
  forall t i, valid_extra grow i ->
    progress m (before_event f t i) (before_event g t i).
Proof.
  cbn [many]. destruct (event grow f) as [z|] eqn:E; [|discriminate].
  intros X t i V.
  exact (join (@event_ok grow f z E t i V) (@many_ok grow n z g X t i V)).
Qed.

Definition clip w f := frame (state f) (firstn w (stack f)) (front f) (count f).
Definition matches (grow:bool) w f g :=
  Nat.eqb (state g) (state f) &&
  bits_eq (front g) (front f) &&
  bits_eq (firstn w (stack g)) (stack f) &&
  (if grow then Nat.leb (count f) (count g) else Nat.eqb (count g) (count f)).
Definition invariant grow f z :=
  exists t i, valid_extra grow i /\ z = before_event f t i.

Lemma covers grow w f g :
  matches grow w f g = true ->
  forall t i, valid_extra grow i -> invariant grow f (before_event g t i).
Proof.
  unfold matches. rewrite !andb_true_iff,Nat.eqb_eq.
  intros [[[E F] S] K] t i V. apply bits_eq_sound in F,S.
  exists (putall (skipn w (stack g)) t), (count g-count f+i).
  assert (LE : count f <= count g).
  { destruct grow; [now apply Nat.leb_le|apply Nat.eqb_eq in K; lia]. }
  split.
  - intros B. subst grow. apply Nat.eqb_eq in K.
    unfold valid_extra in V. specialize (V eq_refl). lia.
  - unfold before_event. rewrite E,F,<-S,<-put_app,firstn_skipn.
    replace (count f + (count g-count f+i)) with (count g+i) by lia.
    reflexivity.
Qed.

Definition loop_check grow w n f :=
  let short := clip w f in
  match many grow (S n) short with
  | None => false
  | Some g => matches grow w short g
  end.

(* A separate theorem for a short loop reached after a very long prefix.
   The caller must prove reachability, including the actual unexamined
   remainder of the tape and the extra copies beyond the guard. *)
Theorem loop_after grow w n f :
  loop_check grow w n f = true ->
  (exists t i, valid_extra grow i /\ reach m blank (before_event f t i)) ->
  ~ halts m.
Proof.
  unfold loop_check. destruct (many _ _ _) as [g|] eqn:E; [|discriminate].
  intros C (t0 & i0 & V0 & R).
  eapply infinite with (good:=invariant grow (clip w f)); [exact R| |].
  - exists (putall (skipn w (stack f)) t0),i0. split; [exact V0|].
    unfold clip,before_event. cbn [state stack front count].
    now rewrite <- put_app,firstn_skipn.
  - intros z (t&i&V&->). exists (before_event g t i). split.
    + exact (@many_positive grow n _ _ E t i V).
    + exact (@covers grow w _ _ C t i V).
Qed.

Theorem loop_sound grow w n f :
  loop_check grow w n f = true ->
  reach m blank (before_event f [] 0) -> ~ halts m.
Proof.
  intros C R. apply (@loop_after grow w n f C).
  exists [],0. split; [intros _; reflexivity|exact R].
Qed.

(* Check the seed as an actual configuration, using trailing zeros only
   for the finite left window. Boot and prefix are run from scratch. *)
Definition same c d :=
  Nat.eqb (control c) (control d) && bits_eq (lhs c) (lhs d) &&
  bits_eq (rhs c) (rhs d).
Lemma same_ok c d : same c d = true -> c=d.
Proof.
  unfold same. rewrite !andb_true_iff,Nat.eqb_eq.
  intros [[E A] B]. apply bits_eq_sound in A,B. destruct c,d.
  cbn in *. congruence.
Qed.
Definition verify (boot zeros:nat) (a:Side) (k prefix period width:nat) (grow:bool) :=
  match run m boot blank, period with
  | Some c, S n =>
    let f := frame (control c) (top (rhs c) :: lhs c ++ repeat false zeros) a k in
    if same c (before_event f [] 0) then
      match many false prefix f with
      | None => false
      | Some g => loop_check grow width n g
      end
    else false
  | _,_ => false
  end.

Theorem verify_sound boot zeros a k prefix period width grow :
  verify boot zeros a k prefix period width grow = true -> ~ halts m.
Proof.
  unfold verify. destruct (run _ _ _) as [c|] eqn:A; [|discriminate].
  destruct period as [|n]; [discriminate|].
  set (f:=frame _ _ _ _).
  destruct (same c _) eqn:B; [|discriminate].
  destruct (many _ _ _) as [g|] eqn:C; [|discriminate].
  intro H. apply (@loop_sound grow width n g H).
  destruct (@many_ok false prefix f g C [] 0 (fun _=>eq_refl)) as [t T].
  exists (boot+t). rewrite run_add,A,(same_ok _ _ B). exact T.
Qed.
End Sound.

Print Assumptions loop_after.
Print Assumptions loop_sound.
Print Assumptions verify_sound.
