Theory CL3_Model_Inductives_BlockHoleFold_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4
  CL3_Model_Inductives_BlockHoleFold_1 CLT_Prelude CLT_Verify_Denote_VClosed
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockOverride  Model_Inductives_BlockHoleFold.lean:129 *)
Theorem CL_Model_blockOverride:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list).
          CL_Model_BlockHoleFacts L env mo d lps ==>
          (!(A:num -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
             (!(t:num). t < d.k ==> mo (CL_Model_BlockData_memberName d t) psi = A t psi) ==>
             (!(rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   (!(j:num).
                      j < LENGTH (d.ctorsM c) ==>
                      (!(i:num).
                         i < LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) ==>
                         (!(ass:'V list).
                            LENGTH ass = i ==>
                            CL_Semantics_SpineFit L rhop
                              (TAKE i (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []))
                              ass ==>
                            CL_Semantics_interp L
                              (CL_Semantics_consList ass
                                 (CL_Semantics_consList
                                    (MAP
                                       (\(c1:num).
                                          FOLDL (CL_SetTheory_app L)
                                            (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop)
                                               (A c1 psi))
                                            (CL_Semantics_frameIdx d.nP rhop))
                                       (COUNT_LIST d.k))
                                    rhop))
                              (CL_List_getD (CL_Model_BlockData_absF d psi c j) i CL_Term_instInhabitedTerm) =
                              CL_Semantics_interp L (CL_Semantics_consList ass rhop)
                                (CL_List_getD (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) i
                                   CL_Term_instInhabitedTerm)))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_BlockHoleFacts_def]) >>
  disch_then (qspecl_then [`psi`, `c`] mp_tac) >> simp [] >>
  disch_then (qspec_then `j` mp_tac) >> simp [CL_Model_DeclaredFieldShapes_def] >>
  strip_tac >>
  qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> _` (qspec_then `rhop` mp_tac) >>
  simp [] >>
  disch_then (qspec_then
    `MAP (\t. FOLDL (CL_SetTheory_app L)
          (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop) (A t psi))
          (CL_Semantics_frameIdx d.nP rhop)) (COUNT_LIST d.k)` mp_tac) >>
  simp [LENGTH_COUNT_LIST] >> impl_tac
  >- (rpt strip_tac >>
      simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST] >>
      qpat_x_assum `!t. t < d.k ==> _` (qspec_then `t` mp_tac) >>
      simp [] >> disch_then (SUBST1_TAC o SYM) >>
      AP_THM_TAC >> AP_TERM_TAC >>
      irule CL_Semantics_interp_closed >>
      fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]) >>
  disch_then (qspec_then `i` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.map_eq_iff_getD  Model_Inductives_BlockHoleFold.lean:158 *)
Theorem CL_Model_map_eq_iff_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (Es:CL_Term_Term list) (is:'V list).
       LENGTH is = LENGTH Es ==>
       (MAP (CL_Semantics_interp L sigma) Es = is <=>
          (!(l:num).
             l < LENGTH Es ==>
             CL_Semantics_interp L sigma (CL_List_getD Es l CL_Term_instInhabitedTerm) =
               CL_List_getD is l (CL_SetTheory_pt L))))
Proof
  rpt strip_tac >>
  ONCE_REWRITE_TAC [LIST_EQ_REWRITE] >>
  simp [EL_MAP, CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED
