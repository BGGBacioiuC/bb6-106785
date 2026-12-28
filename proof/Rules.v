(* A finite certificate checker for one parametric excursion.
   Coq 8.20.1. Compile Pumping.v first. *)
From Coq Require Import List Bool Arith Lia.
Require Export Pumping.
Import ListNotations.

Definition TM := nat -> bool -> option (nat * bool * Direction).

Record Rule := rule {
  q : nat;
  cap : list bool;
  guard : nat;
  offset : nat;
  next : nat;
  newcap : list bool;
  out : nat
}.

Record Cert := cert {
  padIn : nat;
  padOut : nat;
  cells : list (@Column nat bool)
}.

(* Optional compact constructor. Supply one history per cell, including
   the initial pair at cell 0 and [] for each untouched trailing cell.
   Reconstruct symbols from the proposed rule and visits from both cuts.
   A length mismatch gives an empty certificate, rejected by check_rule. *)
Fixpoint weave (xs ys : list bool) (hs : list (@History nat))
      : option (list (@Column nat bool)) :=
  match xs, ys, hs with
  | [], [], [] => Some []
  | x::xs', y::ys', h::hs' =>
      match weave xs' ys' hs' with
      | None => None
      | Some cs => Some (col x y h (length h + length (cut cs)) :: cs)
      end
  | _, _, _ => None
  end.

Definition from_histories (unit tail : list bool) (r : Rule) (a b : nat)
                          (hs : list (@History nat)) : Cert :=
  let xs := cap r ++ copies (guard r) unit ++ tail ++ repeat false a in
  let ys := newcap r ++ copies (out r) unit ++ tail ++ repeat false b in
  cert a b (match weave xs ys hs with Some cs => cs | None => [] end).

(* Each pair contains the state after the crossing to the right and the
   state after the matching return. Compare ordered lists, including repeats. *)
Fixpoint hist_eq (h d : @History nat) : bool :=
  match h, d with
  | [], [] => true
  | (u,v)::hs, (w,z)::ds =>
      Nat.eqb u w && Nat.eqb v z && hist_eq hs ds
  | _, _ => false
  end.

Lemma hist_eq_sound h d : hist_eq h d = true -> h = d.
Proof.
  revert d. induction h as [|[u v] h IH]; intros [|[w z] d]; simpl;
    try discriminate; auto.
  rewrite !andb_true_iff, !Nat.eqb_eq. intros [[-> ->] D]. now rewrite (IH d D).
Qed.

(* Check the local state transitions. Each recursive descent consumes
   exactly one visit. A right move must match the next pair on the right. *)
Fixpoint check_cell (step : TM) (h : @History nat) (x z : bool)
                    (d : @History nat) (n : nat) : bool :=
  match n, h with
  | 0, [] => match d with [] => Bool.eqb x z | _ => false end
  | S k, (u,v)::hs =>
      match step u x with
      | Some (w,y,L) => Nat.eqb w v && check_cell step hs y z d k
      | Some (w,y,R) =>
          match d with
          | [] => false
          | (p,t)::ds => Nat.eqb w p && check_cell step ((t,v)::hs) y z ds k
          end
      | None => false
      end
  | _, _ => false
  end.

Lemma check_cell_sound step h x z d n :
  check_cell step h x z d n = true -> Cell step h x z d n.
Proof.
  revert h x d. induction n as [|k IH]; intros [|[u v] h] x d; simpl;
    try discriminate.
  - destruct d; [|discriminate]. rewrite Bool.eqb_true_iff.
    intros ->. constructor.
  - destruct (step u x) as [[[w y] [|]]|] eqn:E; [| |discriminate].
    + rewrite andb_true_iff, Nat.eqb_eq. intros [-> H].
      eapply answer; [eassumption|now apply IH].
    + destruct d as [|[p t] d]; [discriminate|].
      rewrite andb_true_iff, Nat.eqb_eq. intros [-> H].
      eapply ask; [eassumption|now apply IH].
Qed.

Fixpoint check_cells (step : TM) (cs : list (@Column nat bool)) : bool :=
  match cs with
  | [] => true
  | c::ds => check_cell step (crossings c) (before c) (after c) (cut ds)
                         (visits c) && check_cells step ds
  end.

Lemma check_cells_sound step cs :
  check_cells step cs = true -> Report step (cut cs) cs.
Proof.
  induction cs as [|[x z h n] ds IH]; simpl; [constructor|].
  rewrite andb_true_iff. intros [A B].
  eapply extend; [exact (check_cell_sound _ _ _ _ _ _ A)|now apply IH].
Qed.

Fixpoint bits_eq (xs ys : list bool) : bool :=
  match xs, ys with
  | [], [] => true
  | x::xs', y::ys' => Bool.eqb x y && bits_eq xs' ys'
  | _, _ => false
  end.

Lemma bits_eq_sound xs ys : bits_eq xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl;
    try discriminate; auto.
  rewrite andb_true_iff, Bool.eqb_true_iff. intros [-> E]. now rewrite (IH ys E).
Qed.

(* For nonaligned cuts, the middle word m may be a rotation of unit.
   Let d run from the second cut to the end of the repeated strip.
   Checking m ++ d = d ++ unit lets us transfer all extra copies to
   the end of the strip while leaving the suffix untouched. *)
Definition check_shape (a : list bool) (g : nat) (unit suffix : list bool)
                       (p m t : list bool) : bool :=
  let base := a ++ copies g unit in
  let d := skipn (length p + length m) base in
  (length a <=? length p) &&
  bits_eq (p ++ m ++ d) base &&
  bits_eq t (d ++ suffix) &&
  bits_eq (m ++ d) (d ++ unit).

Lemma transfer (m d unit : list bool) :
  m ++ d = d ++ unit ->
  forall k, copies k m ++ d = d ++ copies k unit.
Proof.
  intros E k. induction k as [|k IH]; simpl; [now rewrite app_nil_r|].
  rewrite <- app_assoc, IH, app_assoc, E. now rewrite app_assoc.
Qed.

Lemma check_shape_sound a g unit suffix p m t :
  check_shape a g unit suffix p m t = true ->
  forall k, p ++ copies (S k) m ++ t = a ++ copies (g+k) unit ++ suffix.
Proof.
  unfold check_shape. set (d := skipn _ _).
  rewrite !andb_true_iff. intros [[[_ P] T] E] k.
  apply bits_eq_sound in P,T,E.
  rewrite T, copies_add. simpl. rewrite <- !app_assoc.
  rewrite (app_assoc (copies k m) d suffix), (transfer m d unit E).
  rewrite !app_assoc in *. now rewrite P.
Qed.

(* Both cuts are measured in cells from position zero. The same interval
   is checked against the input strip and the output strip. *)
Definition check_parts (step : TM) (unit tail : list bool) (r : Rule) (c : Cert)
                       (p m t : list (@Column nat bool)) : bool :=
  (0 <? length unit) &&
  (length p =? offset r) &&
  (length m =? length unit) &&
  hist_eq (cut (p ++ m ++ t)) [(q r, next r)] &&
  hist_eq (cut (m ++ t)) (cut t) &&
  check_cells step (p ++ m ++ t) &&
  check_shape (cap r) (guard r) unit (tail ++ repeat false (padIn c))
              (input p) (input m) (input t) &&
  check_shape (newcap r) (out r) unit (tail ++ repeat false (padOut c))
              (output p) (output m) (output t).

Definition middle (unit : list bool) (r : Rule) (c : Cert) :=
  firstn (length unit) (skipn (offset r) (cells c)).

Definition check_rule (step : TM) (unit tail : list bool) (r : Rule) (c : Cert) :=
  check_parts step unit tail r c (firstn (offset r) (cells c))
              (middle unit r c) (skipn (length unit) (skipn (offset r) (cells c))).

Definition step_count unit r c k :=
  time (cells c) + k * time (middle unit r c).

Theorem check_rule_exact step unit tail r c :
  check_rule step unit tail r c = true ->
  forall k, Walk step [] (q r)
    (cap r ++ copies (guard r + k) unit ++ tail ++ repeat false (padIn c))
    (next r)
    (newcap r ++ copies (out r + k) unit ++ tail ++ repeat false (padOut c))
    (step_count unit r c k).
Proof.
  unfold check_rule, check_parts, step_count.
  set (p := firstn (offset r) (cells c)).
  set (m := middle unit r c).
  set (t := skipn (length unit) (skipn (offset r) (cells c))).
  rewrite !andb_true_iff.
  intros [[[[[[[_ _] _] H] D] C] I] O] k.
  apply hist_eq_sound in H,D. apply check_cells_sound in C.
  rewrite H in C.
  pose proof (pump p m t C D (S k)) as W.
  rewrite (check_shape_sound _ _ _ _ _ _ _ I k),
          (check_shape_sound _ _ _ _ _ _ _ O k) in W.
  assert (E : time (cells c) = time p + (time m + time t)).
  { rewrite <- !time_app. unfold p,m,t,middle. now rewrite !firstn_skipn. }
  rewrite E. replace (time p + (time m + time t) + k * time m)
    with (time p + S k * time m + time t) by lia.
  exact W.
Qed.

Theorem check_rule_sound step unit tail r c :
  check_rule step unit tail r c = true ->
  forall k, exists n, 0 < n /\ Walk step [] (q r)
    (cap r ++ copies (guard r + k) unit ++ tail ++ repeat false (padIn c))
    (next r)
    (newcap r ++ copies (out r + k) unit ++ tail ++ repeat false (padOut c)) n.
Proof.
  intros H k. pose proof (check_rule_exact step unit tail r c H k) as W.
  exists (step_count unit r c k).
  split; [exact (call_pos (split_walk W))|exact W].
Qed.

Print Assumptions check_rule_exact.
Print Assumptions check_rule_sound.
