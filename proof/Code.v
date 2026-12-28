(* Textual tables bind a result to the intended input. On a validated
   two-symbol table, row i starts at offset 7*i. A missing instruction
   has no successor. The theorem below always starts from state 0. *)
From Coq Require Import Strings.Ascii Strings.String Arith List Bool.
Require Export Pumping Rules Tape Return.
Import ListNotations.

Definition parse (code:string) : Table := fun s b =>
  let i := 7*s + if b then 3 else 0 in
  match String.get i code, String.get (S i) code, String.get (S (S i)) code with
  | Some x, Some d, Some t =>
    let n := nat_of_ascii t in
    if (Ascii.eqb x "0"%char || Ascii.eqb x "1"%char) &&
       (Ascii.eqb d "L"%char || Ascii.eqb d "R"%char) &&
       (65 <=? n)%nat && (n <=? 70)%nat
    then Some ((n-65)%nat, Ascii.eqb x "1"%char,
               if Ascii.eqb d "L"%char then L else R)
    else None
  | _,_,_ => None
  end.

Definition entry := (Rule * Cert)%type.
Definition valid (m:Table) (u t:Side) (x:entry) :=
  check_rule m u t (fst x) (snd x).
Definition sound_rules m u t es :=
  forall r c, In (r,c) es -> forall k,
  Walk m [] (q r) (cap r ++ copies (guard r+k) u ++ t ++ repeat false (padIn c))%list
        (next r) (newcap r ++ copies (out r+k) u ++ t ++ repeat false (padOut c))%list
        (step_count u r c k).
Lemma sound_rules_ok m u t es :
  forallb (valid m u t) es = true -> sound_rules m u t es.
Proof.
  rewrite forallb_forall. intros H r c A k.
  apply check_rule_exact. exact (H (r,c) A).
Qed.

(* Finite lookup hints. Reordering these or supplying a different policy
   changes the search, never the soundness implication. *)
Record HintRow := suggest {
  st : nat; prefix : Side; threshold : nat; ranged : bool; hint : Action
}.
Fixpoint choose (h:list HintRow) (s:nat) (a:Side) (n:nat) : Action :=
  match h with
  | [] => Fail
  | row::rest =>
    if Nat.eqb s (st row) && bits_eq a (prefix row) &&
       (if ranged row then Nat.leb (threshold row) n else Nat.eqb (threshold row) n)
    then hint row else choose rest s a n
  end.

Example parse_example :
  parse "0RB1LA_1LA1RB"%string 0 false = Some (1,false,R) /\
  parse "1RB---_0LA0RA"%string 0 true = None.
Proof. split; reflexivity. Qed.

Print Assumptions sound_rules_ok.
