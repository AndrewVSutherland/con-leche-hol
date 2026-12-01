Theory CL3_Model_Inductives_HoleOverride_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Term_Subst_1 CLT_Term_Subst CLT_Semantics_Interp CL_Semantics_Interp_1 CLT_SetTheory_Core
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Reading_SubstFvars_1 CL3_Semantics_NoBVar_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContSubst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem holeBack_shiftP[local]:
  !c k. CL_Semantics_shiftP (\i. c <= i /\ i < c + k) =
        (\i. c + 1 <= i /\ i < c + 1 + k)
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> Cases >>
  simp [CL_Semantics_shiftP_def] >> decide_tac
QED

Theorem holeBack_bvar[local]:
  !nP k x i c.
    (!j. j < nP ==> x j = CL_Term_Term_bvar (nP - 1 - j)) ==>
    ~(c <= i /\ i < c + k) ==>
    CL_Term_Term_liftN k
      (CL_Term_Term_substAV (CL_Model_substTau (nP + k) nP x)
         (CL_Term_Term_bvar i) c) c = CL_Term_Term_bvar i
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> Cases_on `i < c` >-
    simp [CL_Term_Term_substAV_def, CL_Term_Term_liftN_def] >>
  `c + k <= i` by decide_tac >>
  `CL_Model_substTau (nP + k) nP x (i - c) =
   CL_Term_Term_bvar (i - c - k)` by
    (PURE_ONCE_REWRITE_TAC [CL_Model_substTau_def] >> IF_CASES_TAC >-
      (qpat_x_assum `!j. _` (qspec_then `nP + k - 1 - (i - c)` mp_tac) >>
       impl_tac >- decide_tac >> disch_then SUBST1_TAC >>
       AP_TERM_TAC >> decide_tac) >>
     AP_TERM_TAC >> decide_tac) >>
  `~(i - c - k + c < c)` by decide_tac >>
  simp [CL_Term_Term_substAV_def, CL_Term_Term_liftN_def] >> decide_tac
QED

(* Lean: ConLeche.Model.substAV_holeBack_liftN  Model_Inductives_HoleOverride.lean:32 *)
Theorem CL_Model_substAV_holeBack_liftN:
  !(nP:num) (k:num) (x:num -> CL_Term_Term).
    (!(i:num). i < nP ==> x i = CL_Term_Term_bvar (nP - 1 - i)) ==>
    (!(e:CL_Term_Term) (c:num).
       CL_Semantics_NoBVar (\(i:num). c <= i /\ i < c + k) e ==>
       CL_Term_Term_liftN k (CL_Term_Term_substAV (CL_Model_substTau (nP + k) nP x) e c) c = e)
Proof
  rpt gen_tac >> disch_tac >> Induct_on `e` >-
    (PURE_REWRITE_TAC [CL_Semantics_NoBVar_def, BETA_THM] >>
     metis_tac [holeBack_bvar]) >>
  SIMP_TAC bool_ss
    [CL_Semantics_NoBVar_def, holeBack_shiftP, CL_Term_Term_substAV_def,
     CL_Term_Term_liftN_def, CL_Term_Term_11] >>
  rpt strip_tac >> first_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.substE_holeBack  Model_Inductives_HoleOverride.lean:97 *)
Theorem CL_Model_substE_holeBack:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (k:num) (x:num -> CL_Term_Term).
       (!(i:num). i < nP ==> x i = CL_Term_Term_bvar (nP - 1 - i)) ==>
       (!(rho:num -> 'V).
          CL_Semantics_substE L (CL_Model_substTau (nP + k) nP x) 0 rho =
            CL_Semantics_consList (MAP (\(mm:num). CL_Semantics_interp L rho (x (nP + mm))) (COUNT_LIST k))
              rho))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >>
  simp [CL_Model_substE_substTau] >> AP_TERM_TAC >>
  simp [FUN_EQ_THM] >> gen_tac >> IF_CASES_TAC >>
  simp [CL_Semantics_interp_def]
QED
