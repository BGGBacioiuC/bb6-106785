(* Adjacent equal crossing histories. Coq 8.20.1, standard library only.

   Walk [] q xs r ys n means that the head begins on cell 0 in state q,
   first exits at cell -1 in state r after n steps, and changes xs to ys.
   walk_iff_report characterizes these excursions by their cell histories.
   pump allows any number of copies of an interval between equal cuts.
   periodic and periodic_offset specialize to aligned and rotated copies. *)
From Coq Require Import List Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Inductive Direction := L | R.

Section Pumping.
Context {Q Symbol : Type}.
Variable step : Q -> Symbol -> option (Q * Symbol * Direction).

(* A finite piece of tape, in spatial order. The list to the left of the
   head is reversed. The only terminal move is the first exit to the left.
   An undefined transition or a read past the right edge has no derivation.
   Any finite excursion fits by including enough untouched blanks. *)
Inductive Walk : list Symbol -> Q -> list Symbol -> Q -> list Symbol -> nat -> Prop :=
| leave q x xs p y :
    step q x = Some (p,y,L) ->
    Walk [] q (x::xs) p (y::xs) 1
| back z zs q x xs p y r out n :
    step q x = Some (p,y,L) ->
    Walk zs p (z::y::xs) r out n ->
    Walk (z::zs) q (x::xs) r out (1+n)
| forth zs q x xs p y r out n :
    step q x = Some (p,y,R) ->
    Walk (y::zs) p xs r out n ->
    Walk zs q (x::xs) r out (1+n).

(* Reading a finite window never depends on cells beyond its right edge. *)
Lemma pad zs q xs r out n :
  Walk zs q xs r out n -> forall tail,
    Walk zs q (xs ++ tail) r (out ++ tail) n.
Proof.
  induction 1; intro tail.
  - now apply leave.
  - eapply back; [eassumption|exact (IHWalk tail)].
  - eapply forth; [eassumption|exact (IHWalk tail)].
Qed.

(* One complete call from the left. On a right move, first complete
   the call one cell farther right, then resume on the written cell. *)
Inductive Call : Q -> list Symbol -> Q -> list Symbol -> nat -> Prop :=
| ret q x xs p y :
    step q x = Some (p,y,L) ->
    Call q (x::xs) p (y::xs) 1
| recur q x xs p y t ys r out n m :
    step q x = Some (p,y,R) ->
    Call p xs t ys n -> Call t (y::ys) r out m ->
    Call q (x::xs) r out (1+n+m).

Lemma resume q xs r ys n (C : Call q xs r ys n) :
  forall z zs p out m, Walk zs r (z::ys) p out m ->
    Walk (z::zs) q xs p out (n+m).
Proof.
  induction C; intros z zs u v k W.
  - eapply back; eauto.
  - replace (1+n+m+k) with (1+(n+(m+k))) by lia.
    eapply forth; [eassumption|]. now apply IHC1, IHC2.
Qed.

Lemma call_walk q xs r ys n : Call q xs r ys n -> Walk [] q xs r ys n.
Proof.
  induction 1.
  - now apply leave.
  - replace (1+n+m) with (1+(n+m)) by lia.
    eapply forth; [eassumption|]. eapply resume; eauto.
Qed.

Lemma call_pos q xs r ys n : Call q xs r ys n -> 0 < n.
Proof. inversion 1; lia. Qed.

(* Splitting at the first return to the left neighbor. *)
Lemma split_walk n :
  forall zs q xs r out, Walk zs q xs r out n ->
    match zs with
    | [] => Call q xs r out n
    | z::zz => exists t ys a b, Call q xs t ys a /\
                   Walk zz t (z::ys) r out b /\ n = a+b
    end.
Proof.
  induction n using lt_wf_ind; intros zs q xs r out W.
  destruct W as [q x xs p y T | z zs q x xs p y r out k T W |
                  zs q x xs p y r out k T W].
  - now apply ret.
  - exists p, (y::xs), 1, k. auto using ret.
  - destruct (H k ltac:(lia) _ _ _ _ _ W) as (t & ys & a & b & C & V & E).
    pose proof (call_pos C).
    specialize (H b ltac:(lia) _ _ _ _ _ V).
    destruct zs as [|z zz]; simpl in H.
    + subst k. replace (1+(a+b)) with (1+a+b) by lia.
      eapply recur; eauto.
    + destruct H as (u & us & c & d & D & F & G).
      exists u, us, (1+a+c), d. repeat split; eauto using recur; lia.
Qed.

(* Each pair at a cut records the state entering to the right and the
   state returning to the left, both after the crossing move. Pairs are
   in chronological order. At the outer cut the single entry state is
   the initial state, with no crossing step charged for this entry. *)
Definition History := list (Q * Q).

Inductive Batch : History -> list Symbol -> list Symbol -> nat -> Prop :=
| no_calls xs : Batch [] xs xs 0
| more q xs r ys n h zs m :
    Call q xs r ys n -> Batch h ys zs m ->
    Batch ((q,r)::h) xs zs (n+m).

(* A column executes a batch on one cell, producing a batch of calls
   for its right neighbor. Its cost counts steps initiated on this cell. *)
Inductive Cell : History -> Symbol -> Symbol -> History -> nat -> Prop :=
| idle x : Cell [] x x [] 0
| answer q x r y h z d n :
    step q x = Some (r,y,L) ->
    Cell h y z d n -> Cell ((q,r)::h) x z d (1+n)
| ask q x p y t r h z d n :
    step q x = Some (p,y,R) ->
    Cell ((t,r)::h) y z d n ->
    Cell ((q,r)::h) x z ((p,t)::d) (1+n).

(* Every step crosses one of this cell's two boundaries. A left step
   closes a pair on the left. A right step opens a pair on the right. *)
Lemma cell_visits h x z d n :
  Cell h x z d n -> n = length h + length d.
Proof. induction 1; simpl in *; lia. Qed.

Lemma link h x z d n (C : Cell h x z d n) :
  forall xs ys m, Batch d xs ys m -> Batch h (x::xs) (z::ys) (n+m).
Proof.
  induction C; intros xs ys m B.
  - inversion B; subst. constructor.
  - eapply more with (n:=1) (m:=n+m); eauto using ret.
  - inversion B as [| ? ? ? us a ? ? b D E]; subst.
    specialize (IHC _ _ _ E).
    inversion IHC as [| ? ? ? vs c ? ? f F G]; subst.
    replace (1+n+(a+b)) with ((1+a+c)+f) by lia.
    eapply more; eauto using recur.
Qed.

Record Column := col {
  before : Symbol;
  after : Symbol;
  crossings : History;
  visits : nat
}.

Definition input := map before.
Definition output := map after.
Definition time (cs : list Column) := fold_right Nat.add 0 (map visits cs).
Definition cut (cs : list Column) : History :=
  match cs with [] => [] | c::_ => crossings c end.

(* The last boundary is never crossed. A column's outgoing history
   is exactly its right neighbor's incoming history. *)
Inductive Report : History -> list Column -> Prop :=
| empty : Report [] []
| extend h x z d n cs :
    Cell h x z d n -> Report d cs -> Report h (col x z h n :: cs).

Lemma report_batch h cs : Report h cs -> Batch h (input cs) (output cs) (time cs).
Proof. induction 1; [constructor|]. exact (link H IHReport). Qed.

Lemma unchanged xs :
  exists cs, Report [] cs /\ input cs = xs /\ output cs = xs /\ time cs = 0.
Proof.
  induction xs as [|x xs (cs & A & B & C & D)].
  - exists []. repeat split. constructor.
  - exists (col x x [] 0 :: cs). simpl. unfold input, output, time in *.
    simpl. rewrite B,C,D. repeat split. eauto using extend, idle.
Qed.

Lemma prepend q xs r ys n (C : Call q xs r ys n) :
  forall h cs, Report h cs -> input cs = ys ->
  exists ds, Report ((q,r)::h) ds /\ input ds = xs /\
             output ds = output cs /\ time ds = n + time cs.
Proof.
  induction C; intros h cs A B.
  - destruct A as [|h u z d a cs D E]; [discriminate|].
    simpl in B. inversion B; subst.
    exists (col x z ((q,p)::h) (1+a) :: cs). repeat split.
    eauto using extend, answer.
  - destruct (IHC2 _ _ A B) as (ds & D & E & F & G).
    inversion D as [| ? u z d a us U V]; subst.
    simpl in E. inversion E; subst.
    destruct (IHC1 _ _ V eq_refl) as (vs & W & X & Y & Z).
    exists (col x z ((q,r)::h) (1+a) :: vs). split.
    + eauto using extend, ask.
    + simpl in *. unfold input, output, time in *. rewrite X,Y.
      simpl in *. repeat split; [assumption | lia].
Qed.

Lemma batch_report h xs ys n : Batch h xs ys n ->
  exists cs, Report h cs /\ input cs = xs /\ output cs = ys /\ time cs = n.
Proof.
  induction 1 as [xs | q xs r ys n h zs m C _ (cs & A & B & D & E)].
  - apply unchanged.
  - destruct (prepend C A B) as (ds & F & G & H & I).
    exists ds. now rewrite H,I,D,E.
Qed.

Theorem walk_iff_report q xs r ys n :
  Walk [] q xs r ys n <->
  exists cs, Report [(q,r)] cs /\ input cs = xs /\ output cs = ys /\ time cs = n.
Proof.
  split.
  - intros W. apply batch_report. replace n with (n+0) at 1 by lia.
    eapply more; [exact (split_walk W)|constructor].
  - intros (cs & A & <- & <- & <-). apply call_walk.
    pose proof (report_batch A) as B.
    inversion B as [| ? ? ? us a ? ? b D E]; subst.
    inversion E; subst. now rewrite Nat.add_0_r in *.
Qed.

Lemma report_cut h cs : Report h cs -> h = cut cs.
Proof. destruct 1; reflexivity. Qed.

Corollary column_visits h c cs :
  Report h (c::cs) -> visits c = length (crossings c) + length (cut cs).
Proof.
  inversion 1 as [| ? ? ? ? ? ? C D]; subst.
  rewrite <- (report_cut D). exact (cell_visits C).
Qed.

Lemma suffix h pre cs :
  Report h (pre ++ cs) -> Report (cut cs) cs.
Proof.
  revert h. induction pre.
  - intros h A. simpl in A. now rewrite <- (report_cut A).
  - intros h A. inversion A; subst. eauto.
Qed.

(* Any valid suffix can be substituted at equal crossing history. *)
Lemma splice h pre cs ds :
  Report h (pre ++ cs) -> cut cs = cut ds ->
  Report (cut ds) ds -> Report h (pre ++ ds).
Proof.
  revert h. induction pre as [|c pre IH]; intros h A B D.
  - simpl in A. now rewrite (report_cut A), B.
  - inversion A; subst. simpl. eauto using extend.
Qed.

Fixpoint copies {A : Type} (k : nat) (u : list A) : list A :=
  match k with
  | 0 => []
  | S j => u ++ copies j u
  end.

Lemma pump_report h pre mid post :
  Report h (pre ++ mid ++ post) ->
  cut (mid ++ post) = cut post ->
  forall k, Report h (pre ++ copies k mid ++ post).
Proof.
  intros A B k.
  pose proof (suffix pre (mid ++ post) A) as M.
  rewrite B in M.
  assert (D : Report (cut post) (copies k mid ++ post)).
  { induction k.
    - exact (suffix mid post M).
    - simpl. rewrite <- app_assoc.
      eapply splice; [exact M|exact (report_cut IHk)|].
      now rewrite <- (report_cut IHk). }
  eapply splice; [exact A|now rewrite B, <- (report_cut D)|].
  now rewrite <- (report_cut D).
Qed.

Lemma time_app cs ds : time (cs ++ ds) = time cs + time ds.
Proof.
  unfold time. rewrite map_app.
  induction (map visits cs); simpl; lia.
Qed.

Lemma time_copies k cs : time (copies k cs) = k * time cs.
Proof. induction k; [reflexivity|]. simpl. now rewrite time_app, IHk. Qed.

Lemma map_copies {A B} (f : A -> B) k cs :
  map f (copies k cs) = copies k (map f cs).
Proof. induction k; [reflexivity|]. simpl. now rewrite map_app, IHk. Qed.

(* Pump to any number of copies, including zero. *)
Theorem pump q r pre mid post :
  Report [(q,r)] (pre ++ mid ++ post) ->
  cut (mid ++ post) = cut post ->
  forall k, Walk [] q (input pre ++ copies k (input mid) ++ input post)
                      r (output pre ++ copies k (output mid) ++ output post)
                      (time pre + k * time mid + time post).
Proof.
  intros A B k. apply walk_iff_report.
  exists (pre ++ copies k mid ++ post).
  split; [now apply pump_report|].
  unfold input, output. rewrite !map_app, !map_copies, !time_app, time_copies.
  repeat split; lia.
Qed.

(* One extra unit. No test on the final symbols is needed. *)
Corollary duplicate q r pre mid post :
  Report [(q,r)] (pre ++ mid ++ post) ->
  cut (mid ++ post) = cut post ->
  Walk [] q (input (pre ++ mid ++ mid ++ post))
          r (output (pre ++ mid ++ mid ++ post))
          (time (pre ++ mid ++ post) + time mid).
Proof.
  intros A B. apply walk_iff_report.
  exists (pre ++ mid ++ mid ++ post).
  split.
  - pose proof (pump_report pre mid post A B 2) as D.
    simpl in D. now rewrite app_nil_r, <- app_assoc in D.
  - rewrite !time_app. repeat split; lia.
Qed.

Lemma copies_add {A : Type} i j (u : list A) :
  copies (i+j) u = copies i u ++ copies j u.
Proof. induction i; [reflexivity|]. simpl. now rewrite IHi, app_assoc. Qed.

(* Aligned unit inside a periodic strip followed by a blank tail. The
   prefix [left] starts at the initial head and can be any known word. *)
Corollary periodic q r pre mid post left unit blank i j b :
  Report [(q,r)] (pre ++ mid ++ post) ->
  cut (mid ++ post) = cut post ->
  input pre = left ++ copies i unit ->
  input mid = unit ->
  input post = copies j unit ++ repeat blank b ->
  Walk [] q (left ++ copies (i+2+j) unit ++ repeat blank b)
          r (output pre ++ output mid ++ output mid ++ output post)
          (time (pre ++ mid ++ post) + time mid).
Proof.
  intros A B C D E. pose proof (duplicate pre mid post A B) as W.
  unfold input, output in *. rewrite !map_app, C, D, E in W.
  rewrite !copies_add. simpl. rewrite app_nil_r.
  rewrite <- !app_assoc in *. exact W.
Qed.

(* Cuts may also lie partway through successive units A ++ B.
   The inserted interval is the rotation B ++ A. The original strip
   contains i+2+j units. Duplicating the interval gives i+3+j. *)
Corollary periodic_offset q r pre mid post left A B blank i j b :
  Report [(q,r)] (pre ++ mid ++ post) ->
  cut (mid ++ post) = cut post ->
  input pre = left ++ copies i (A ++ B) ++ A ->
  input mid = B ++ A ->
  input post = B ++ copies j (A ++ B) ++ repeat blank b ->
  Walk [] q (left ++ copies (i+3+j) (A ++ B) ++ repeat blank b)
          r (output pre ++ output mid ++ output mid ++ output post)
          (time (pre ++ mid ++ post) + time mid).
Proof.
  intros D E F G H. pose proof (duplicate pre mid post D E) as W.
  unfold input, output in *. rewrite !map_app, F, G, H in W.
  rewrite !copies_add. simpl. rewrite app_nil_r.
  rewrite <- !app_assoc in *. exact W.
Qed.

End Pumping.

Print Assumptions pad.
Print Assumptions walk_iff_report.
Print Assumptions column_visits.
Print Assumptions splice.
Print Assumptions pump.
Print Assumptions duplicate.
Print Assumptions periodic.
Print Assumptions periodic_offset.
