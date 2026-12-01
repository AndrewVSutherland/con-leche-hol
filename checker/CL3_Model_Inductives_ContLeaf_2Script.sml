Theory CL3_Model_Inductives_ContLeaf_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Verify_EnvWF_1 CL_Verify_Shift_1 CL_Semantics_Kit_1 CLT_Verify_Denote_VClosed
  CLT_Kernel_Expr CLT3_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp
  CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted CL_Verify_Denote_Shift_2 CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CL_Model_Rules_IotaSoundKit_1 CLT_Verify_EnvWF
  CL_Verify_Denote_Lemmas_1 CLT_Verify_Level CLT_Kernel_Level CLT_Model_Currency CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_Inductives_TargetCallKit_1 CL3_Model_Inductives_TargetCallKit_2 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_ContLeaf_1
  CL_Model_Rules_RedSoundKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfp_frameFullFit  Model_Inductives_ContLeaf.lean:59 *)
Theorem CL_Model_lfp_frameFullFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(psi:CL_Name -> num) (sigma:num -> 'V).
                CL_Semantics_Sat L (REVERSE (D.params psi)) sigma ==>
                (!(is:'V list).
                   CL_Semantics_SpineFit L sigma (D.ids mm psi) is ==>
                   CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH (D.params psi)) 0 sigma)
                     (D.pars mm psi ++ D.ids mm psi)
                     (CL_Semantics_frameIdx (LENGTH (D.params psi)) sigma ++ is))))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpClause L (FST mp) D` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [CL_Model_EnvModelM_def] >> metis_tac []) >>
  `LENGTH (D.pars mm psi) = LENGTH (D.params psi) /\
   CL_Semantics_Sat L (REVERSE (D.pars mm psi)) sigma` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` mp_tac >>
     PURE_REWRITE_TAC [CL_Model_LfpClause_def] >> metis_tac []) >>
  irule CL_Semantics_SpineFit_append >>
  simp [CL_Semantics_consList_frameIdx] >>
  metis_tac [CL_Model_spineFit_frameIdx_of_sat]
QED

(* Lean: ConLeche.Model.keyFit_of_wd  Model_Inductives_ContLeaf.lean:71 *)
Theorem CL_Model_keyFit_of_wd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(us:CL_Level list) (dep:num) (args:CL_Expr list) (wa:CL_Term_Term).
                   CL_Verify_denote (FST mp) env phi dep
                     (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) args) =
                     SOME wa ==>
                   LENGTH args =
                     LENGTH (D.pars mm (CL_Level_substFn phi cv.levelParams us)) +
                       LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) ==>
                   LENGTH us = LENGTH cv.levelParams /\
                   (?(vs:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi dep args vs /\
                      wa =
                        CL_Term_Term_mkAppN
                          (FST mp (CL_Model_LfpDatum_member D mm) (CL_Level_substFn phi cv.levelParams us))
                          vs /\
                      (!(rho:num -> 'V).
                         CL_Model_WellDenotedTy L rho wa ==>
                         (!(sigma:num -> 'V).
                            CL_Semantics_SpineFit L sigma
                              (D.pars mm (CL_Level_substFn phi cv.levelParams us) ++
                                 D.ids mm (CL_Level_substFn phi cv.levelParams us))
                              (MAP (CL_Semantics_interp L rho) vs)))))))))
Proof
  rpt strip_tac >>
  drule CL_Verify_denote_mkAppN_inv >> rpt strip_tac >>
  drule_all CL_Model_Rules_denote_const_arityK >>
  simp [CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
  gvs [] >> qexists_tac `vs` >> simp [] >> rpt strip_tac >>
  drule_then (qspecl_then
    [`CL_Term_Term_sort (D.w (CL_Level_substFn phi cv.levelParams us))`,
     `D.pars mm (CL_Level_substFn phi cv.levelParams us) ++
      D.ids mm (CL_Level_substFn phi cv.levelParams us)`,
               `FST mp (CL_Model_LfpDatum_member D mm)
                  (CL_Level_substFn phi cv.levelParams us)`,
               `vs`, `rho`, `sigma`] mp_tac)
    CL_Model_spineFit_of_wellDenoted_mkAppN_pi >>
  impl_tac >- (
    rpt conj_tac
    >- (irule CL_Model_WellDenotedTy_ne_pt >> simp [])
    >- fs [CL_Model_WellDenotedTy_def]
    >- (drule_then (qspecl_then [`env`, `mp`] mp_tac)
          CL_Model_EnvModelM_member_mem_tower >>
        simp [] >> disch_then (qspec_then `D` mp_tac) >> simp [] >>
        disch_then (qspec_then `mm` mp_tac) >> simp [])
    >- (qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ _ _`
          (mp_tac o MATCH_MP (SPEC_ALL CL_Model_DenoteSpine_length_eq)) >>
        simp [LENGTH_APPEND, ADD_COMM] >> metis_tac [])) >>
  simp []
QED
