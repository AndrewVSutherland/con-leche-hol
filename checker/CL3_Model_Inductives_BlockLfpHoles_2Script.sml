Theory CL3_Model_Inductives_BlockLfpHoles_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT3_Kernel_Env CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Inductives_BlockLfpHoles_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality block_toLfp_idx:
  CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) = CL_Model_BlockData_idx L d
Proof
  simp [FUN_EQ_THM, CL_Model_LfpDatum_idx_def, CL_Model_BlockData_toLfp_def,
        CL_Model_BlockData_idx_def]
QED

(* Lean: ConLeche.Model.BlockModelAt.toLfp  Model_Inductives_BlockLfpHoles.lean:91 *)
Theorem CL_Model_BlockModelAt_toLfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData) (lps:CL_Name list).
          CL_Model_BlockModelAt L env m names d ==>
          CL_Model_BlockHoleFacts L env m d lps ==>
          CL_Model_LfpResIdxFit L (CL_Model_BlockData_toLfp d) ==>
          (!(psi:CL_Name -> num).
             CL_Model_BlockData_w d psi <> 0 ==>
             (!(c:num) (j:num) (fs:'V list). d.inj psi c j fs <> CL_SetTheory_pt L)) ==>
          (!(psi:CL_Name -> num) (psi':CL_Name -> num).
             CL_Model_BlockData_w d psi <> 0 ==>
             CL_Model_BlockData_w d psi' <> 0 ==>
             (!(c:num) (j:num) (fs:'V list). d.inj psi c j fs = d.inj psi' c j fs)) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             CL_Model_BlockData_w d psi <> 0 ==>
             (!(X:num -> 'V).
                CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                  (CL_Model_BlockData_toLfp d).N
                  (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                  X ==>
                (!(c:num).
                   c < (CL_Model_BlockData_toLfp d).N ==>
                   (!(j:num).
                      j < (CL_Model_BlockData_toLfp d).nctors c ==>
                      CL_Semantics_FieldsOkB L ((CL_Model_BlockData_toLfp d).w psi)
                        (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                        ((CL_Model_BlockData_toLfp d).fields psi c j))))) ==>
          CL_Model_LfpClause L m (CL_Model_BlockData_toLfp d)))
Proof
  let
    val ds = [block_toLfp_idx, CL_Model_LfpDatum_carrier_def,
              CL_Model_LfpDatum_member_def, CL_Model_BlockData_memberName_def,
              CL_Model_BlockData_tup_def, CL_Model_BlockData_toLfp_def]
    fun solve_from pats ths =
      MAP_EVERY (fn p => qpat_x_assum p mp_tac) pats >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac ths
  in
    rpt strip_tac
    >> RULE_ASSUM_TAC (SIMP_RULE (srw_ss ())
         (CL_Model_BlockModelAt_def :: CL_Model_BlockHoleFacts_def :: ds))
    >> qpat_x_assum `d.memberNames = names /\ _` strip_assume_tac
    >> qpat_x_assum `(!c. _ ==> !j ctor. _ ==> CL_Model_BlockCtorRead _ _ _ _ _ _ _ _) /\ _`
         strip_assume_tac
    >> simp_tac (srw_ss ()) (CL_Model_LfpClause_def :: ds)
    >> rpt conj_tac
    >> TRY (first_assum ACCEPT_TAC)
    >- simp_tac (srw_ss ()) [CL_Model_BlockData_N_def]
    >- (rpt (gen_tac ORELSE disch_tac)
        >> `!i. i < LENGTH (d.ctorsM c) ==>
               LENGTH (CL_Model_BlockData_absF d psi c i) =
               LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) i [])`
             by (qpat_x_assum `!psi c. _ ==> !j. _ ==> CL_Model_DeclaredFieldShapes _ _ _ _ _ _ _ _ _`
                   (qspecl_then [`psi`, `c`] mp_tac)
                 >> impl_tac >- first_assum ACCEPT_TAC
                 >> simp_tac (srw_ss ()) [CL_Model_DeclaredFieldShapes_def]
                 >> metis_tac [])
        >> solve_from [`!i. i < LENGTH (d.ctorsM c) ==> _`,
                  `j < LENGTH (d.ctorsM c)`, `j' < LENGTH (d.ctorsM c)`,
                  `LENGTH fs = _`, `LENGTH fs' = _`, `d.inj psi c j fs = _`,
                  `CL_Model_BlockData_w d psi <> 0`, `c < CL_Model_BlockData_N d`,
                  `!psi. CL_Model_BlockData_w d psi <> 0 ==> !c. _ ==> !j fs j' fs'. _`]
                 [])
    >- (rpt strip_tac
        >> `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
              (CL_Semantics_consList ass rho)`
             by solve_from [`CL_SetTheory L`, `CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ass`]
                      [CL_Model_BlockData_satOfSpine]
        >> `CL_Model_BlockData_DeclaredFit L d psi (CL_Semantics_consList ass rho) t c j fs`
             by solve_from [`!psi rhop. _ ==> !c. _ ==> !t. _ ==> !j fs. _ <=> CL_Model_BlockData_DeclaredFit _ _ _ _ _ _ _ _`,
                       `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _`,
                       `CL_Semantics_Sat L _ (CL_Semantics_consList ass rho)`,
                       `c < CL_Model_BlockData_N d`, `L.Mem t _`] []
        >> qpat_x_assum `CL_Model_BlockData_DeclaredFit _ _ _ _ _ _ _ _`
             (strip_assume_tac o REWRITE_RULE [CL_Model_BlockData_DeclaredFit_def])
        >> `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))`
             by solve_from [`j < LENGTH (d.ctorsM c)`] [oEL_EQ_EL]
        >> qpat_assum `oEL j (d.ctorsM c) = SOME _`
             (fn th => simp_tac (srw_ss ()) [CL_List_getD_def, CL_Option_getD_def, th])
        >> solve_from [`!c. _ ==> !j ctor. _ ==> !psi rho ass fs. _`,
                  `c < CL_Model_BlockData_N d`, `oEL j (d.ctorsM c) = SOME _`,
                  `CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ass`,
                  `CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) _ fs`] [])
    >- solve_from [`!psi. LENGTH (CL_Model_BlockData_params d psi) = _`,
              `!psi mm. mm < d.k ==> LENGTH (TAKE _ _) = _`] []
    >- solve_from [`!psi mm. mm < d.k ==> !rho. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==> _`] []
    >- solve_from [`!psi mm. mm < d.k ==> !rho. CL_Semantics_Sat L (REVERSE (TAKE _ _)) rho ==> _`] []
  end
QED
