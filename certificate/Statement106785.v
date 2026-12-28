(* Audit the literal table and the initial configuration, independently
   of the table parser and of the compressed representation. *)
From BusyCoq Require Import Individual62 BB6StreamEngine BB6Stream.
From Coq Require Import String List.
Local Close Scope sym_scope.
Local Open Scope string_scope.

Module Statement106785.
Definition code := "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC".
Definition literal (p : state * sym) : option (sym * dir * state) :=
  match p with
  | (A,S0) => Some (S1,R,B) | (A,S1) => Some (S1,L,D)
  | (B,S0) => Some (S1,R,C) | (B,S1) => Some (S0,R,C)
  | (C,S0) => Some (S1,L,D) | (C,S1) => Some (S0,R,E)
  | (D,S0) => Some (S0,L,B) | (D,S1) => Some (S0,L,A)
  | (E,S0) => Some (S0,R,F) | (E,S1) => Some (S1,L,A)
  | (F,S0) => None          | (F,S1) => Some (S1,R,C)
  end.

Example every_entry : forall q s, M106785.tm (q,s) = literal (q,s).
Proof. intros [] []; reflexivity. Qed.
Example round_trip : TM_to_str M106785.tm = code.
Proof. reflexivity. Qed.
Example engine_table : Stream106785.tm = M106785.tm.
Proof. reflexivity. Qed.
Example initial_tape : c0 = (A,(const S0,S0,const S0)).
Proof. reflexivity. Qed.
Example edge_size : List.length (Stream106785.flat Stream106785.w03) = 288.
Proof. vm_compute. reflexivity. Qed.

Theorem from_blank :
  ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC")
         (A,(const S0,S0,const S0)).
Proof. exact M106785.nonhalt. Qed.

Check M106785.nonhalt.
Check every_entry.
Check initial_tape.
Check edge_size.
Check from_blank.
Print Assumptions from_blank.
End Statement106785.
