(* A deterministic partial binary machine. Both sides are infinite blank
   beyond a finite list, with the cell nearest the head first. State 0 is A.
   A missing instruction stops the run before the next write. *)
From Coq Require Import Bool Arith List Lia.
Require Import Pumping.
Import ListNotations.
Set Implicit Arguments.

Definition Table := nat -> bool -> option (nat * bool * Direction).
Definition Side := list bool.
Definition top (s:Side) := hd false s.
Definition pop (s:Side) := tl s.
Definition put (b:bool) (s:Side) : Side :=
  match b,s with false,[] => [] | _,_ => b::s end.
Definition putall (xs s:Side) := fold_right put s xs.
Lemma top_put b s : top (put b s) = b.
Proof. destruct b,s; reflexivity. Qed.
Lemma pop_put b s : pop (put b s) = s.
Proof. destruct b,s; reflexivity. Qed.
Lemma put_app a b s : putall (a++b) s = putall a (putall b s).
Proof. apply fold_right_app. Qed.
Lemma pad_zero n : putall (repeat false n) [] = [].
Proof. induction n; [reflexivity|]. change (put false (putall (repeat false n) []) = []). now rewrite IHn. Qed.

(* At [atR] the head scans the first cell of r. At [atL] it scans the
   first cell of l. Both describe the same physical cut. *)
Record Config := atR { control : nat; lhs : Side; rhs : Side }.
Definition atL q l r := atR q (pop l) (put (top l) r).
Definition blank := atR 0 [] [].
Definition move (m:Table) (c:Config) : option Config :=
  match m (control c) (top (rhs c)) with
  | None => None
  | Some (q,b,L) => Some (atL q (lhs c) (put b (pop (rhs c))))
  | Some (q,b,R) => Some (atR q (put b (lhs c)) (pop (rhs c)))
  end.
Fixpoint run m n c :=
  match n with
  | O => Some c
  | S k => match move m c with Some d => run m k d | None => None end
  end.
Definition halts m := exists n, run m n blank = None.
Definition reach m c d := exists n, run m n c = Some d.
Definition progress m c d := exists n, run m (S n) c = Some d.
Lemma run_add m n k c : run m (n+k) c =
  match run m n c with Some d => run m k d | None => None end.
Proof. induction n in c |- *; simpl; auto. destruct (move m c); auto. Qed.
Lemma join m c d e : progress m c d -> reach m d e -> progress m c e.
Proof. intros [i A] [j B]. exists (i+j). change (run m (S i+j) c=Some e).
  now rewrite run_add,A. Qed.
Lemma forget m c d : progress m c d -> reach m c d.
Proof. intros [k H]. now exists (S k). Qed.
Lemma infinite m (good:Config->Prop) c :
  reach m blank c -> good c ->
  (forall z, good z -> exists d, progress m z d /\ good d) -> ~ halts m.
Proof.
  intros [n A] G H [t B].
  assert (forall k, exists i d, k<=i /\ run m i blank=Some d /\ good d).
  { induction k.
    - exists n,c. repeat split; auto; lia.
    - destruct IHk as (i&d&K&D&F).
      destruct (H _ F) as (e&[j J]&E).
      exists (i+S j),e. rewrite run_add,D. repeat split; auto; lia. }
  destruct (H0 t) as (i&d&K&D&_).
  replace i with (t+(i-t)) in D by lia. rewrite run_add,B in D. discriminate.
Qed.

Definition flip (m:Table) : Table := fun q x =>
  match m q x with
  | Some (p,b,L) => Some (p,b,R)
  | Some (p,b,R) => Some (p,b,L)
  | None => None
  end.
Lemma flip_twice m q x : flip (flip m) q x = m q x.
Proof. unfold flip. now destruct (m q x) as [[[t b] []]|]. Qed.
Definition reflect c := atL (control c) (rhs c) (lhs c).

(* Leading and internal zeros are explicit. Storing only words with no
   trailing blank makes reflection an exact equality on reachable states. *)
Definition clean s := put (top s) (pop s) = s.
Lemma clean_blank : clean [].
Proof. reflexivity. Qed.
Lemma clean_put x s : clean (put x s).
Proof. unfold clean. now rewrite top_put,pop_put. Qed.

Definition normal s := putall s [] = s.
Lemma normal_put x s : normal s -> normal (put x s).
Proof. unfold normal,putall. destruct x,s; simpl; intros E; try reflexivity; now rewrite E. Qed.
Lemma normal_split s : normal s -> clean s /\ normal (pop s).
Proof.
  destruct s as [|x s]; [split;reflexivity|].
  unfold normal,putall. intros E.
  change (put x (fold_right put [] s)=x::s) in E.
  assert (F:=f_equal pop E). rewrite pop_put in F.
  split; [unfold clean; cbn [pop top hd tl]; now rewrite F in E|exact F].
Qed.
Lemma reflect_move m c : normal (lhs c) ->
  move (flip m) (reflect c) = option_map reflect (move m c).
Proof.
  intros N. destruct (normal_split N) as [E _].
  unfold reflect at 1. unfold move,flip. cbn [atL control lhs rhs].
  rewrite top_put,pop_put.
  destruct (m (control c) (top (rhs c))) as [[[q b] []]|]; try reflexivity.
  cbn [option_map]. unfold reflect,atL. cbn [control lhs rhs]. rewrite top_put,pop_put.
  unfold clean in E. now rewrite E.
Qed.
Lemma reflect_run m n c : normal (lhs c) ->
  run (flip m) n (reflect c) = option_map reflect (run m n c).
Proof.
  induction n in c |- *; intro N; [reflexivity|].
  cbn [run]. rewrite reflect_move by exact N.
  unfold move. destruct (m (control c) (top (rhs c))) as [[[q b] []]|]; simpl option_map.
  - apply IHn. exact (proj2 (normal_split N)).
  - apply IHn. now apply normal_put.
  - reflexivity.
Qed.
Lemma reflect_nonhalt m : ~ halts (flip m) -> ~ halts m.
Proof.
  intros F [t T]. apply F. exists t.
  change (run (flip m) t (reflect blank) = None).
  rewrite reflect_run by reflexivity. now rewrite T.
Qed.

Lemma readR m q l x r :
  move m (atR q l (put x r)) =
  match m q x with
  | Some (p,b,L) => Some (atL p l (put b r))
  | Some (p,b,R) => Some (atR p (put b l) r)
  | None => None end.
Proof. unfold move. cbn [control lhs rhs]. now rewrite top_put,pop_put. Qed.
Lemma readL m q l x r :
  move m (atL q (put x l) r) =
  match flip m q x with
  | Some (p,b,L) => Some (atR p (put b l) r)
  | Some (p,b,R) => Some (atL p l (put b r))
  | None => None end.
Proof.
  unfold atL at 1. rewrite top_put,pop_put,readR.
  unfold flip. now destruct (m q x) as [[[t b] []]|].
Qed.

Lemma put_cons x xs t : putall (x::xs) t = put x (putall xs t).
Proof. reflexivity. Qed.

(* Cross either way with an arbitrary untouched continuation. *)
Lemma enterR m q xs p ys n : Call m q xs p ys n ->
  forall l t, run m n (atR q l (putall xs t)) = Some (atL p l (putall ys t)).
Proof.
  induction 1; intros a z; rewrite put_cons; cbn [Nat.add run].
  - now rewrite readR,H.
  - rewrite readR,H,run_add,IHCall1.
    unfold atL at 1. rewrite top_put,pop_put. exact (IHCall2 a z).
Qed.
Lemma enterL m q xs p ys n : Call (flip m) q xs p ys n ->
  forall t r, run m n (atL q (putall xs t) r) = Some (atR p (putall ys t) r).
Proof.
  induction 1; intros z a; rewrite put_cons; cbn [Nat.add run].
  - now rewrite readL,H.
  - rewrite readL,H,run_add,IHCall1.
    specialize (IHCall2 z a). unfold atL at 1 in IHCall2.
    rewrite put_cons, top_put,pop_put in IHCall2. exact IHCall2.
Qed.

(* Both left and right calls are checked only inside the supplied window.
   The empty word is a hard boundary, including on an all-zero tape. *)
Fixpoint walk (m:Table) (fuel:nat) (previous:Side) (q:nat) (xs:Side)
  : option (nat * Side) :=
  match fuel, xs with
  | S k, x::rest =>
    match m q x with
    | None => None
    | Some (p,b,R) => walk m k (b::previous) p rest
    | Some (p,b,L) =>
      match previous with
      | [] => Some (p,b::rest)
      | y::ys => walk m k ys p (y::b::rest)
      end
    end
  | _,_ => None
  end.
Lemma walk_sound m fuel z q xs p ys :
  walk m fuel z q xs = Some (p,ys) -> exists n, Walk m z q xs p ys n.
Proof.
  induction fuel in z,q,xs |- *; [discriminate|].
  destruct xs as [|x xs]; [discriminate|]. cbn [walk].
  destruct (m q x) as [[[t b] []]|] eqn:E; [| |discriminate].
  - destruct z as [|y z].
    + intro A. inversion A; subst. exists 1. now apply leave.
    + intro A. apply IHfuel in A. destruct A as [n W].
      exists (1+n). eapply back; eassumption.
  - intro A. apply IHfuel in A. destruct A as [n W].
    exists (1+n). eapply forth; eassumption.
Qed.
Lemma call_sound m fuel q xs p ys :
  walk m fuel [] q xs = Some (p,ys) -> exists n, Call m q xs p ys n.
Proof.
  intros E. apply walk_sound in E. destruct E as [n W].
  exists n. exact (split_walk W).
Qed.

Print Assumptions infinite.
Print Assumptions reflect_nonhalt.
Print Assumptions enterL.
Print Assumptions enterR.
Print Assumptions call_sound.
