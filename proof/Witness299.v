(* The long calculation is represented by two explicit boolean tests.
   Their truth is a premise here, not inferred from any C++ transcript. *)
From Coq Require Import Bool Arith List NArith Lia.
Require Import Code Stream299 Reach299 Frames299 Cut299 Trip299.
Import ListNotations StreamFrame Crossing.
Open Scope list_scope.

(* Increasing the gap after several long visits avoids leaving a large
   explicit interval unpacked. This choice never authorizes a transition. *)
Inductive Policy := Short | Once | Twice | Wide (width:nat).
Definition gap pol := match pol with Wide n => n | _ => 64 end.
Definition update (pol:Policy) (remaining:nat) :=
 match remaining with
 | S _ => Short
 | O => match pol with
   | Short => Once | Once => Twice | Twice => Wide 128
   | Wide n => Wide (Nat.min (Nat.pow 2 19) (n+n+128)) end end.
Record Job := job { data:Frame; policy:Policy }.
Definition start (f:Frame) := job f Short.
Definition contains j := covers (data j).
Definition advance f := match f with None=>None | Some j=>
 match next299 (gap (policy j)) (data j) with
 | Some (z,rem) => Some (job z (update (policy j) rem))
 | None => None end end.
Definition clip299 f := match f with None=>None | Some j=> Some (job (weaken (data j)) (policy j)) end.
Definition goodstep (fn:option Job -> option Job) :=
 forall f g c, fn (Some f) = Some g -> contains f c ->
 exists d, reach tm299 c d /\ contains g d.
Definition strictstep (fn:option Job -> option Job) :=
 forall f g c, fn (Some f) = Some g -> contains f c ->
 exists d, progress tm299 c d /\ contains g d.
Lemma strict_advance : strictstep advance.
Proof.
 intros f g c H [a [b ->]]. cbn [advance] in H.
 destruct (next299 (gap (policy f)) (data f)) as [[z last]|] eqn:E;try discriminate.
 inversion H;subst. exists (Free z a b);split;[exact (next_ok _ _ _ a b last E)|].
 now exists a,b.
Qed.
Lemma advance_preserves : goodstep advance.
Proof.
 intros f g c E H. destruct (strict_advance _ _ _ E H) as (d&P&I).
 exists d. split;[now apply forget|assumption].
Qed.
Lemma clip_preserves : goodstep clip299.
Proof.
 intros f g c E H. inversion E; subst. exists c;split;[now exists 0|unfold contains;cbn [data];now apply weaker].
Qed.
Lemma seq_preserves fn gn :
  gn None=None -> goodstep fn -> goodstep gn -> goodstep (fun c=>gn (fn c)).
Proof.
 intros Z X Y f g c E H. destruct (fn (Some f)) as [u|] eqn:A;[|congruence].
 destruct (X _ _ _ A H) as (d&R&I). destruct (Y _ _ _ E I) as (e&S&J).
 exists e; split;[eapply combine;eassumption|assumption].
Qed.
Lemma iter_none (fn:option Job -> option Job) k :
 fn None=None -> N.iter k fn None=None.
Proof. intro H. induction k using N.peano_ind;[reflexivity|]. now rewrite N.iter_succ,IHk. Qed.
Lemma iter_preserves fn k :
 fn None=None -> goodstep fn -> goodstep (N.iter k fn).
Proof.
 intros Z P. induction k using N.peano_ind.
 - intros f g c E H. inversion E;subst. exists c. split;[now exists 0|auto].
 - intros f g c E H. rewrite N.iter_succ in E. exact (seq_preserves _ _ Z IHk P _ _ c E H).
Qed.
Definition block299 (f:option Job) := clip299 (N.iter 4096%N advance f).
Lemma block_none : block299 None=None.
Proof. unfold block299. rewrite iter_none;reflexivity. Qed.
Lemma block_preserves : goodstep block299.
Proof.
 unfold block299. apply seq_preserves;try reflexivity.
 - exact (iter_preserves advance 4096%N eq_refl advance_preserves).
 - exact clip_preserves.
Qed.
Definition repeat299 n m f :=
 N.iter m advance (N.iter n block299 f).
Lemma repeat_ok n m : goodstep (repeat299 n m).
Proof.
 unfold repeat299. apply seq_preserves.
 - apply iter_none; reflexivity.
 - exact (iter_preserves _ _ block_none block_preserves).
 - exact (iter_preserves _ _ eq_refl advance_preserves).
Qed.
Lemma strict_repeat n m : strictstep (repeat299 n (N.succ m)).
Proof.
 intros f g c E H. unfold repeat299 in E. rewrite N.iter_succ in E.
 change (advance (repeat299 n m (Some f)) = Some g) in E.
 destruct (repeat299 n m (Some f)) as [h|] eqn:P;[|discriminate].
 destruct (repeat_ok _ _ _ _ c P H) as (d&[i A]&I).
 destruct (strict_advance _ _ d E I) as (e&[j B]&J).
 exists e. split;[|exact J]. exists (i+j).
 rewrite <- Nat.add_succ_r,run_add,A. exact B.
Qed.

Lemma left_normal m k c d :
 normal (lhs c) -> run m k c = Some d -> normal (lhs d).
Proof.
 induction k as [|k IH] in c|-*.
 - cbn [run]. intros A B;inversion B;subst;assumption.
 - intros H. cbn [run]. unfold move.
   destruct (m (control c) (top (rhs c))) as [[[q b] []]|];try discriminate;
   intro E; eapply IH;[|exact E| |exact E].
   + exact (proj2 (@normal_split _ H)).
   + exact (@normal_put _ _ H).
Qed.
Definition boot_left := match at_chunk 10006%N with Some c=>lhs c | _=>[] end.
Definition initial299 := F boot_left [].
Lemma initial_ok : exists c, reach tm299 blank c /\ covers initial299 c.
Proof.
 destruct boot299 as [l H]. exists (atR 2 l (stream [])).
 split;[eexists;exact H|].
 unfold initial299,boot_left. rewrite chunk_ok,table_run,H.
 exists [],[]. cbn [east west lhs]. unfold shown. cbn [app orient].
 assert (P : putall l [] = l).
 { exact (left_normal _ _ blank (atR 2 l (stream [])) eq_refl H). }
 rewrite P. reflexivity.
Qed.
Definition matches299 edge (s:option Job) :=
 match s with None=>false | Some f=>enters edge (data f) end.
Definition reaches_edge edge :=
 matches299 edge (repeat299 262144%N 0%N (Some (start initial299))).
Definition closes_edge edge :=
 matches299 edge (repeat299 148209%N 3197%N (Some (start (F edge [])))).
Lemma sound_by edge u v :
 goodstep u -> strictstep v ->
 matches299 edge (u (Some (start initial299)))=true ->
 matches299 edge (v (Some (start (F edge []))))=true ->
 ~halts tm299.
Proof.
 intros U V A B. unfold matches299 in *.
 destruct (u (Some (start initial299))) as [f|] eqn:I;[|discriminate].
 destruct (v (Some (start (F edge [])))) as [g|] eqn:J;[|discriminate].
 destruct initial_ok as (c&M&C).
 destruct (U _ _ c I C) as (d&N&D).
 apply (@infinite tm299 (covers (F edge [])) d).
 - exact (combine _ _ _ M N).
 - exact (cover_start _ (data f) _ A D).
 - intros z Z.
   destruct (V _ _ z J Z) as (e&P&E).
   exists e. split;[assumption|exact (cover_start _ (data g) _ B E)].
Qed.
Theorem replay_sound edge :
 reaches_edge edge = true -> closes_edge edge = true -> ~ halts tm299.
Proof.
 exact (sound_by edge _ _ (repeat_ok 262144%N 0%N) (strict_repeat 148209%N 3196%N)).
Qed.
Print Assumptions replay_sound.
