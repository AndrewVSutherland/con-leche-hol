Theory CL3_Model_IndTele_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Term_Syntax CL_T3TeleS
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PiTeleAV  Model_IndTele.lean:47 *)
Inductive CL_Model_PiTeleAV:
[CL_Model_PiTeleAV_nil:]
  (!(TT:CL_Term_Term). CL_Model_PiTeleAV 0 TT [] TT)
[CL_Model_PiTeleAV_cons:]
  (!(k:num) (A:CL_Term_Term) (B:CL_Term_Term) (R:CL_Term_Term) (Gamma:CL_Term_Term list).
     CL_Model_PiTeleAV k B Gamma R ==> CL_Model_PiTeleAV (k + 1) (CL_Term_Term_pi A B) (Gamma ++ [A]) R)
End
(* Lean: ConLeche.Model.PiTeleAV.length  Model_IndTele.lean:53 *)
Theorem CL_Model_PiTeleAV_length:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV k TT Gamma R ==> LENGTH Gamma = k
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> simp []
QED
(* Lean: ConLeche.Model.PiTeleAV.succ_inv  Model_IndTele.lean:60 *)
Theorem CL_Model_PiTeleAV_succ_inv:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV (k + 1) TT Gamma R ==>
    (?(A:CL_Term_Term) (B:CL_Term_Term) (Gamma':CL_Term_Term list).
       TT = CL_Term_Term_pi A B /\ Gamma = Gamma' ++ [A] /\ CL_Model_PiTeleAV k B Gamma' R)
Proof
  rpt gen_tac >> simp [Once CL_Model_PiTeleAV_cases] >> metis_tac []
QED
(* Lean: ConLeche.Model.consN  Model_IndTele.lean:70 *)
Definition CL_Model_consN_def:
  (CL_Model_consN : 'V list -> (num -> 'V) -> num -> 'V) [] (rho:num -> 'V) = rho /\
  (CL_Model_consN : 'V list -> (num -> 'V) -> num -> 'V) ((t:'V) :: (ts:'V list)) (rho:num -> 'V) =
    CL_Model_consN ts (CL_Semantics_cons t rho)
End
(* Lean: ConLeche.Model.consN_cons  Model_IndTele.lean:76 *)
Theorem CL_Model_consN_cons:
  !(t:'V) (ts:'V list) (rho:num -> 'V).
    CL_Model_consN (t :: ts) rho = CL_Model_consN ts (CL_Semantics_cons t rho)
Proof
  simp [CL_Model_consN_def]
QED
(* Lean: ConLeche.Model.consN_shift  Model_IndTele.lean:80 *)
Theorem CL_Model_consN_shift:
  !(ts:'V list) (rho:num -> 'V) (j:num). CL_Model_consN ts rho (j + LENGTH ts) = rho j
Proof
  Induct_on `ts`
  >- simp [CL_Model_consN_def]
  >> rpt gen_tac
  >> `j + SUC (LENGTH ts) = SUC j + LENGTH ts` by simp [ADD_CLAUSES]
  >> asm_simp_tac bool_ss [CL_Model_consN_cons, LENGTH, CL_Semantics_cons_def]
QED
(* Lean: ConLeche.Model.consN_getElem?  Model_IndTele.lean:95 *)
Theorem CL_Model_consN_getElemQ:
  !(ts:'V list) (rho:num -> 'V) (j:num).
    j < LENGTH ts ==> oEL (LENGTH ts - 1 - j) ts = SOME (CL_Model_consN ts rho j)
Proof
  Induct_on `ts`
  >- simp []
  >> simp [CL_Model_consN_cons, SUC_SUB1]
  >> rpt strip_tac
  >> Cases_on `j < LENGTH ts`
  >- (`LENGTH ts - j <> 0` by decide_tac
      >> `(LENGTH ts - j) - 1 = LENGTH ts - 1 - j` by decide_tac
      >> asm_simp_tac bool_ss [oEL_def])
  >> `j = LENGTH ts` by decide_tac
  >> qpat_x_assum `j = LENGTH ts` SUBST_ALL_TAC
  >> qspecl_then [`ts`, `CL_Semantics_cons h rho`, `0`] mp_tac CL_Model_consN_shift
  >> simp [oEL_def, CL_Semantics_cons_def]
QED
