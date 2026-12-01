Theory CL3_Model_Inductives_ContLeaf_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Model_Rules_Inputs CLT_Term_Syntax CL_Model_Rules_IotaSoundKit_1
  CL_Model_Reading_Levels_2 CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Rules_Motive
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Model_Env_Laws CL_Verify_Denote_Shift_2 CLT_Kernel_ExprOps
  CL_Model_OpenedCtx_1 CLT_Semantics_Tower_TowerKit CLT_Rules_Rel CL_Verify_InstLevels_1 CLT_Kernel_Level
  CL_Model_Rules_Sound_2 CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Model_Env_EnvModel_1 CL_Verify_Denote_Closed_1 CLT_Verify_Level CLT_Model_Currency
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Env_LfpFormer_1 CL3_Model_Env_LfpFormer_2 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_IndStageKit_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
  CL3_Model_Inductives_ContLeaf_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.keyRunFit  Model_Inductives_ContLeaf.lean:326 *)
Theorem CL_Model_keyRunFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(ty:CL_Expr).
          ~CL_Expr_hasFvar ty ==>
          CL_Expr_looseBVarsBounded 0 ty ==>
          (!(lps:CL_Name list) (us:CL_Level list) (d:num) (ds:CL_Expr list).
             CL_Rules_CertsF env d (CL_Expr_instantiateLevelParams lps us ty) ds ==>
             (!(ab:CL_Term_Term list) (u:num).
                CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
                  SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
                (!(rho:num -> 'V).
                   CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) ==>
                LENGTH ds <= LENGTH ab ==>
                (!(Deltaa:CL_Term_Term list).
                   LENGTH Deltaa = d ==>
                   (!(x:CL_Expr).
                      MEM x ds ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env (FST mp) phi d Deltaa x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi d ds dsa ==>
                      (!(rho:num -> 'V).
                         CL_Semantics_Sat L Deltaa rho ==>
                         (!(x:CL_Expr). MEM x ds ==> CL_Model_LeavesGr L env (FST mp) phi d x rho) ==>
                         CL_Semantics_SpineFit L (\(j:num). rho (j + d)) (TAKE (LENGTH ds) ab)
                           (MAP (CL_Semantics_interp L rho) dsa) /\
                         (!(a:CL_Term_Term). MEM a dsa ==> CL_Semantics_WellDenoted L rho a))))))))
Proof
  rpt (FIRST [gen_tac, disch_tac]) >>
  qpat_x_assum `CL_Model_EnvModel L env (FST mp) /\ _` strip_assume_tac >>
  `!n psi. CL_Term_Term_Closed (FST mp n psi)` by fs [CL_Model_EnvModel_def] >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams lps us ty)` by
    simp [CL_Expr_hasFvar_instantiateLevelParams] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams lps us ty)` by
    simp [CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  `CL_Verify_denote (FST mp) env phi 0 (CL_Expr_instantiateLevelParams lps us ty) =
     SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))` by
    (imp_res_tac CL_Model_denotePInstLevels >> simp []) >>
  `!n psi k. CL_Term_Term_liftN 1 (FST mp n psi) k = FST mp n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `!k. CL_Term_Term_liftN 1 (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) k =
       CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)` by
    metis_tac [CL_Verify_denote_liftN_eq_self] >>
  `CL_Verify_denote (FST mp) env phi d (CL_Expr_instantiateLevelParams lps us ty) =
     SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))` by
    metis_tac [CL_Verify_denote_depth_of_closed] >>
  `CL_Model_Rules_Frame d (CL_Expr_instantiateLevelParams lps us ty) /\
   CL_Model_CtxOkS L env (FST mp) phi d Deltaa (CL_Expr_instantiateLevelParams lps us ty)` by
    metis_tac [CL_Model_Rules_frame_of_not_hasFvar] >>
  `CL_Model_LeavesGr L env (FST mp) phi d (CL_Expr_instantiateLevelParams lps us ty) rho` by
    simp [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Model_Rules_CertsFSem L env (FST mp) phi d (CL_Expr_instantiateLevelParams lps us ty) ds` by
    metis_tac [CL_Model_Rules_certsF_sound] >>
  pop_assum (mp_tac o REWRITE_RULE [CL_Model_Rules_CertsFSem_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Deltaa`, `CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)`, `dsa`] mp_tac) >>
  NTAC 4 (impl_tac >- simp []) >>
  disch_then (qx_choose_then `resta` (qspec_then `rho` mp_tac)) >>
  NTAC 4 (impl_tac >- simp []) >> strip_tac >>
  `CL_Term_Term_bvarsBelow 0 (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))` by
    metis_tac [CL_Verify_denote_bvarsBelow, CL_Expr_WScoped_of_not_hasFvar] >>
  `ab = TAKE (LENGTH ds) ab ++ DROP (LENGTH ds) ab` by simp [TAKE_DROP] >>
  qabbrev_tac `pre = TAKE (LENGTH ds) ab` >>
  qabbrev_tac `post = DROP (LENGTH ds) ab` >>
  `CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) =
   CL_Semantics_mkPisAV pre (CL_Semantics_mkPisAV post (CL_Term_Term_sort u))` by
    metis_tac [CL_Model_mkPisAV_append] >>
  `LENGTH dsa = LENGTH pre` by
    (imp_res_tac CL_Model_DenoteSpine_length_eq >> simp [Abbr`pre`, LENGTH_TAKE]) >>
  `CL_Model_PiTeleAV (LENGTH pre)
     (CL_Semantics_mkPisAV pre (CL_Semantics_mkPisAV post (CL_Term_Term_sort u)))
     (REVERSE pre) (CL_Semantics_mkPisAV post (CL_Term_Term_sort u))` by
    (irule CL_Model_piTeleAV_of_stripPisAV >> simp [CL_Model_stripPisAV_mkPisAV]) >>
  `CL_Semantics_SpineFit L rho pre (MAP (CL_Semantics_interp L rho) dsa)` by
    (irule CL_Model_spineFit_of_chain >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >>
     qspec_then `L` mp_tac CL_Model_teleFitPA_to_chain >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`LENGTH pre`,
       `CL_Semantics_mkPisAV pre (CL_Semantics_mkPisAV post (CL_Term_Term_sort u))`,
       `REVERSE pre`, `CL_Semantics_mkPisAV post (CL_Term_Term_sort u)`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`dsa`, `rho`, `resta`] mp_tac) >>
     impl_tac >- simp [] >>
     impl_tac >- metis_tac [] >>
     disch_then ACCEPT_TAC) >>
  `CL_Semantics_DomsBelow 0 pre` by metis_tac [CL_Model_bvarsBelow_mkPisAV_inv] >>
  conj_tac
  >- (qspec_then `L` mp_tac CL_Model_spineFit_congr_below >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`pre`, `0`, `rho`, `\(j:num). rho (j + d)`,
                              `MAP (CL_Semantics_interp L rho) dsa`] mp_tac) >>
      simp [])
  >> metis_tac []
QED
