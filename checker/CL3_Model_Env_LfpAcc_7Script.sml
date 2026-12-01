Theory CL3_Model_Env_LfpAcc_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Tg CL3_SetTheory_Derive_Pair_1 CL3_SetTheory_Derive_Universe_1 CL3_Model_Env_LfpAcc_1
  CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5
  CL3_Model_Env_LfpAcc_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.finUnion  Model_Env_LfpAcc.lean:225 *)
Definition CL_Model_LfpDatum_finUnion_def:
  (CL_Model_LfpDatum_finUnion : 'V CL_SetTheory_ops -> (num -> 'V) -> num -> 'V) (L:'V CL_SetTheory_ops)
    (f:num -> 'V)
    0 =
    CL_SetTheory_empty L /\
  (CL_Model_LfpDatum_finUnion : 'V CL_SetTheory_ops -> (num -> 'V) -> num -> 'V) (L:'V CL_SetTheory_ops)
    (f:num -> 'V)
    (SUC (n:num)) =
    CL_SetTheory_binUnion L (CL_Model_LfpDatum_finUnion L f n) (f n)
End

(* Lean: ConLeche.Model.LfpDatum.subset_finUnion  Model_Env_LfpAcc.lean:230 *)
Theorem CL_Model_LfpDatum_subset_finUnion:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (n:num) (i:num).
       i < n ==> CL_SetTheory_Subset L (f i) (CL_Model_LfpDatum_finUnion L f n))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `n` >>
  simp [CL_Model_LfpDatum_finUnion_def] >>
  rw [CL_SetTheory_Subset_def] >>
  simp [CL_SetTheory_mem_binUnion] >>
  Cases_on `i = n` >> gvs [] >>
  `i < n` by decide_tac >> metis_tac [CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.Model.LfpDatum.finUnion_mem  Model_Env_LfpAcc.lean:239 *)
Theorem CL_Model_LfpDatum_finUnion_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w':num).
       w' <> 0 ==>
       (!(f:num -> 'V) (n:num).
          (!(i:num). i < n ==> L.Mem (f i) (CL_SetTheory_tg L w')) ==>
          L.Mem (CL_Model_LfpDatum_finUnion L f n) (CL_SetTheory_tg L w')))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gen_tac >>
  Induct_on `n` >> simp [CL_Model_LfpDatum_finUnion_def, CL_SetTheory_empty_mem_tg] >>
  strip_tac >>
  `L.Mem (CL_Model_LfpDatum_finUnion L f n) (CL_SetTheory_tg L w')` by
    (first_x_assum irule >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `L.Mem (f n) (CL_SetTheory_tg L w')` by (first_x_assum irule >> decide_tac) >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L w')` by simp [CL_SetTheory_tg_isTGUniverse] >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_tg L w')` by simp [CL_SetTheory_empty_mem_tg] >>
  metis_tac [CL_IsTGUniverse_binUnion_mem]
QED
