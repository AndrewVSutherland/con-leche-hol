(* UNTRUSTED shared theory: the type of dependent field-set telescopes `ConLeche.SetTheory.Tower.TeleS`
   (ConLeche/SetModel/TupleTower.lean:66).  Lean:
     inductive TeleS (V : Type u) : Nat → Type u where
       | nil : TeleS V 0
       | cons {n : Nat} (A : V) (B : V → TeleS V n) : TeleS V (n + 1)
   HOL4's Datatype cannot define a type that recurses under `V -> _`; the type is an instance of HOL4's `inftree`
   (as T1's BT): nil = iLf (), cons A B = iNd A B.  The length index is not part of the type: `CL_TeleS_ok n T` says that
   T is a telescope of length n, and is a hypothesis wherever Lean writes `T : TeleS V n` for a quantified T. *)
Theory CL_T3TeleS
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list inftree CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Type CL_SetTheory_Tower_TeleS = “:(unit, 'V, 'V) inftree”

Overload CL_SetTheory_Tower_TeleS_nil = “iLf () : (unit, 'V, 'V) inftree”
Overload CL_SetTheory_Tower_TeleS_cons = “iNd : 'V -> ('V -> (unit, 'V, 'V) inftree) -> (unit, 'V, 'V) inftree”

Inductive CL_TeleS_ok:
  CL_TeleS_ok 0 CL_SetTheory_Tower_TeleS_nil /\
  (!n A B. (!a. CL_TeleS_ok n (B a)) ==> CL_TeleS_ok (SUC n) (CL_SetTheory_Tower_TeleS_cons A B))
End

(* structural induction *)
Theorem CL_TeleS_induction:
  !P. P CL_SetTheory_Tower_TeleS_nil /\ (!A B. (!a. P (B a)) ==> P (CL_SetTheory_Tower_TeleS_cons A B)) ==>
      !tele. P (tele : 'V CL_SetTheory_Tower_TeleS)
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac inftree_ind >> rw [] >> gvs [oneTheory.one]
QED

(* structural recursion *)
Theorem CL_TeleS_Axiom:
  !z g. ?h : 'V CL_SetTheory_Tower_TeleS -> 'r.
    h CL_SetTheory_Tower_TeleS_nil = z /\ !A B. h (CL_SetTheory_Tower_TeleS_cons A B) = g A B (h o B)
Proof
  rpt gen_tac >>
  mp_tac (ISPECL [“\(u:unit). (z:'r)”, “g : 'V -> ('V -> 'V CL_SetTheory_Tower_TeleS) -> ('V -> 'r) -> 'r”] inftree_Axiom) >>
  simp []
QED

Theorem CL_TeleS_nchotomy:
  !tele : 'V CL_SetTheory_Tower_TeleS. tele = CL_SetTheory_Tower_TeleS_nil \/ ?A B. tele = CL_SetTheory_Tower_TeleS_cons A B
Proof
  ho_match_mp_tac CL_TeleS_induction >> simp []
QED

Theorem CL_TeleS_distinct:
  CL_SetTheory_Tower_TeleS_nil <> CL_SetTheory_Tower_TeleS_cons A B
Proof
  simp []
QED

Theorem CL_TeleS_11:
  CL_SetTheory_Tower_TeleS_cons A B = CL_SetTheory_Tower_TeleS_cons A' B' <=> A = A' /\ B = B'
Proof
  simp []
QED

(* the length index: inversion *)
Theorem CL_TeleS_ok_0:
  CL_TeleS_ok 0 tele <=> tele = CL_SetTheory_Tower_TeleS_nil
Proof
  simp [Once CL_TeleS_ok_cases]
QED

Theorem CL_TeleS_ok_SUC:
  CL_TeleS_ok (SUC n) tele <=> ?A B. tele = CL_SetTheory_Tower_TeleS_cons A B /\ !a. CL_TeleS_ok n (B a)
Proof
  simp [Once CL_TeleS_ok_cases]
QED

Theorem CL_TeleS_ok_nil:
  CL_TeleS_ok n CL_SetTheory_Tower_TeleS_nil <=> n = 0
Proof
  simp [Once CL_TeleS_ok_cases]
QED

Theorem CL_TeleS_ok_cons:
  CL_TeleS_ok n (CL_SetTheory_Tower_TeleS_cons A B) <=> ?m. n = SUC m /\ !a. CL_TeleS_ok m (B a)
Proof
  simp [Once CL_TeleS_ok_cases]
QED

(* a test of the encoding: Lean's FitsS (TupleTower.lean:74) is accepted by Definition with the index as an argument *)
Definition CL_TeleS_test_fits_def:
  (CL_TeleS_test_fits (mem:'V -> 'V -> bool) 0 CL_SetTheory_Tower_TeleS_nil [] <=> T) /\
  (CL_TeleS_test_fits mem 0 CL_SetTheory_Tower_TeleS_nil (v :: vs) <=> F) /\
  (CL_TeleS_test_fits mem (SUC n) (CL_SetTheory_Tower_TeleS_cons A B) [] <=> F) /\
  (CL_TeleS_test_fits mem (SUC n) (CL_SetTheory_Tower_TeleS_cons A B) (a :: as) <=> mem a A /\ CL_TeleS_test_fits mem n (B a) as)
End
