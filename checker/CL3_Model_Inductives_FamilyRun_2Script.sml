Theory CL3_Model_Inductives_FamilyRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CLT_Model_Rules_Inputs CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp
  CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Model_Rules_Motive CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CL_Verify_EnvWF_1
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote
  CLT_Verify_InferLeaves CLT_Kernel_PropWhen CLT3_Kernel_Inductives_StructParts CL3_Verify_Rules_Refine_1
  CL3_Model_CtxOkP_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_NestPosRed_1
  CL3_Model_Inductives_NestPosRed_2 CL3_Model_Inductives_NestPosRed_3 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_Laws_1 CL3_Model_Capstone_1 CL3_Model_Env_CanonCrest_1
  CL3_Model_Env_CanonCrest_2 CL3_Model_Inductives_FamilyRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem familyRun_stored_type:
  CL_Model_EnvModel L env m /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
  ~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type /\
  CL_Verify_ConstsBound env cv.type
Proof
  strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_ConstWF env (CL_ConstantInfo_indInfo cv caps)` by metis_tac [CL_EnvWF_def] >>
  drule CL_Verify_envWF_constsBound >>
  disch_then (qspec_then `CL_ConstantInfo_indInfo cv caps` mp_tac) >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem familyRun_type_read:
  CL_Model_EnvModelM L env m blocks /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
  (!psi. ?ta. CL_Verify_denote m env psi 0 cv.type = SOME ta) /\
  (!psi ta. CL_Verify_denote m env psi 0 cv.type = SOME ta ==>
            !rho. CL_Model_WellDenotedTy L rho ta)
Proof
  strip_tac >> drule CL_Env_findQ_mem >> strip_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  conj_tac
  >- (qpat_x_assum `!c. MEM c _ ==> !psi. ?ta. _`
        (qspec_then `CL_ConstantInfo_indInfo cv caps` mp_tac) >>
      simp [CL_ConstantInfo_toConstantVal_def])
  >> qpat_x_assum `!c. MEM c _ ==> !psi ta. _ ==> !rho. CL_Model_WellDenotedTy _ _ _`
       (qspec_then `CL_ConstantInfo_indInfo cv caps` mp_tac) >>
  simp [CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.familyTelescope_read  Model_Inductives_FamilyRun.lean:122 *)
Theorem CL_Model_familyTelescope_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
          CL_formerDefHeaded cv ==>
          (!(FF:num) (ty:CL_Expr).
             CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok ty ==>
             (!(psi:CL_Name -> num). CL_Model_Rules_RulesInputs L env (FST mp) psi) ==>
             ~CL_Expr_hasFvar ty /\
             CL_Expr_looseBVarsBounded 0 ty /\
             CL_Verify_ConstsBound env ty /\
             (!(psi:CL_Name -> num).
                ?(ta0:CL_Term_Term) (ab:CL_Term_Term list) (u:num).
                  CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta0 /\
                  CL_Verify_denote (FST mp) env psi 0 ty =
                    SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
                  LENGTH ab = caps.nparams + caps.nIdx /\
                  (!(rho:num -> 'V).
                     CL_Semantics_interp L rho ta0 =
                       CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
                     CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  drule CL_familyTelescope_cases >>
  simp [CL_reducedFormer_CheckM_def, CL_Except_bind_ok] >>
  strip_tac >>
  rename1 `CL_whnfTelescope_CheckM _ _ _ _ _ = CL_Except_ok a` >>
  PairCases_on `a` >> gvs [] >>
  drule_then assume_tac CL_Rules_whnfTelescope_teleRed >>
  `~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type /\
   CL_Verify_ConstsBound env cv.type` by metis_tac [familyRun_stored_type] >>
  `CL_Expr_fvarLeaves cv.type = []` by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Model_Rules_Frame 0 cv.type` by
    simp [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def, CL_Expr_WScoped_of_not_hasFvar] >>
  `!psi. CL_Model_CtxOkP L env (FST mp) psi 0 [] cv.type` by simp [CL_Model_CtxOkP_def] >>
  `(!psi. ?ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta) /\
   (!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
             !rho. CL_Model_WellDenotedTy L rho ta)` by metis_tac [familyRun_type_read] >>
  sg `!psi. ?ta ab. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta /\
            CL_Verify_denote (FST mp) env psi 0 (CL_closeTelescope a0 0 (CL_Expr_sort a1)) =
              SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1))) /\
            LENGTH ab = caps.nparams + caps.nIdx /\
            CL_Model_Rules_GradedTy L [] (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1))) /\
            (!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_interp L rho ta =
                   CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1)))) /\
            CL_Model_Rules_Frame 0 (CL_closeTelescope a0 0 (CL_Expr_sort a1))`
  >- (gen_tac >>
     qpat_x_assum `!psi. ?ta. _` (qspec_then `psi` strip_assume_tac) >>
     `CL_Model_Rules_GradedTy L [] ta` by (rw [CL_Model_Rules_GradedTy_def] >> metis_tac []) >>
     qexists_tac `ta` >> simp [] >>
     `CL_Model_Rules_RulesInputs L env (FST mp) psi` by simp [] >>
     sg `?ab. CL_Verify_denote (FST mp) env psi 0 (CL_closeTelescope a0 0 (CL_Expr_sort a1)) =
              SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1))) /\
            LENGTH ab = caps.nparams + caps.nIdx /\
            CL_Model_Rules_GradedTy L [] (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1))) /\
            (!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_interp L rho ta =
                   CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval psi a1)))) /\
            CL_Model_Rules_Frame 0 (CL_closeTelescope a0 0 (CL_Expr_sort a1)) /\
            CL_Model_Rules_LeavesSub (CL_closeTelescope a0 0 (CL_Expr_sort a1)) cv.type`
     >- (irule CL_Model_teleRed_read >> simp [] >> metis_tac [ADD_COMM])
     >> qexists_tac `ab` >> fs [AC ADD_ASSOC ADD_COMM])
  >>
  qpat_x_assum `!psi. ?ta ab. _` (fn th =>
    qspec_then `(\_:CL_Name. 0)` strip_assume_tac th >> assume_tac th) >>
  `~CL_Expr_hasFvar (CL_closeTelescope a0 0 (CL_Expr_sort a1))` by
    metis_tac [CL_Model_Rules_Frame_def, CL_Expr_WScoped_fvarsBelow, CL_Expr_not_hasFvar_of_fvarsBelow_zero] >>
  `CL_Expr_fvarLeaves (CL_closeTelescope a0 0 (CL_Expr_sort a1)) = []` by
    metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  sg `CL_Verify_ConstsBound env (CL_closeTelescope a0 0 (CL_Expr_sort a1))`
  >- (metis_tac [CL_Model_constsBound_of_read, MEM])
  >>
  fs [CL_Model_Rules_Frame_def] >>
  gen_tac >> qpat_x_assum `!psi. ?ta ab. _` (qspec_then `psi` strip_assume_tac) >>
  qexistsl_tac [`ta'`,`ab'`,`CL_Level_eval psi a1`] >>
  fs [CL_Model_Rules_GradedTy_def, CL_Semantics_Sat_nil, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Model.FormerRead  Model_Inductives_FamilyRun.lean:176 *)
Definition CL_Model_FormerRead_def:
  (CL_Model_FormerRead : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_LfpDatum -> num -> CL_Expr -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (D:'V CL_Model_LfpDatum)
    (mm:num)
    (ty:CL_Expr) <=>
    ~CL_Expr_hasFvar ty /\
    CL_Expr_looseBVarsBounded 0 ty /\
    CL_Verify_ConstsBound env ty /\
    (!(psi:CL_Name -> num).
       ?(ab:CL_Term_Term list) (u:num).
         CL_Verify_denote (FST mp) env psi 0 ty = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
         LENGTH ab = LENGTH (D.pars mm psi ++ D.ids mm psi) /\
         (!(rho:num -> 'V).
            CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) =
              CL_Semantics_interp L rho
                (CL_Semantics_mkPisAV (D.pars mm psi ++ D.ids mm psi) (CL_Term_Term_sort (D.w psi))) /\
            CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))))
End

(* Lean: ConLeche.Model.FormerRead.sort_eq  Model_Inductives_FamilyRun.lean:188 *)
Theorem CL_Model_FormerRead_sort_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum) (mm:num) (ty:CL_Expr).
          CL_Model_FormerRead L env mp D mm ty ==>
          (!(psi:CL_Name -> num) (ab:CL_Term_Term list) (u:num).
             CL_Verify_denote (FST mp) env psi 0 ty = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
             (!(rho:num -> 'V) (vs:'V list).
                CL_Semantics_SpineFit L rho (D.pars mm psi ++ D.ids mm psi) vs ==> u = D.w psi))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerRead_def]) >>
  qpat_x_assum `!psi. ?ab u. _` (qspec_then `psi` strip_assume_tac) >>
  `ab' = ab /\ u' = u` by metis_tac [SOME_11, CL_Model_mkPisAV_sort_inj] >>
  gvs [] >>
  qpat_x_assum `!rho. _ /\ _` (qspec_then `rho` strip_assume_tac) >>
  mp_tac (Q.SPEC `L` CL_Semantics_spineFit_iff_of_mkPisAV_eq) >> simp [] >>
  disch_then (qspecl_then [`D.pars mm psi ++ D.ids mm psi`,`ab`,`rho`,`rho`,`D.w psi`,`u`] mp_tac) >>
  simp [] >> disch_then (qspec_then `vs` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.familyRead  Model_Inductives_FamilyRun.lean:200 *)
Theorem CL_Model_familyRead:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(FF:num) (ty:CL_Expr).
                   CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps =
                     CL_Except_ok ty ==>
                   CL_Model_FormerRead L env mp D mm ty)))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpReads L (FST mp) env D /\ CL_Model_LfpCaps L env D` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     qpat_x_assum `!D. MEM D _ ==> _` (qspec_then `D` mp_tac) >> simp []) >>
  qpat_x_assum `CL_Model_LfpReads _ _ _ _`
    (qspec_then `mm` mp_tac o REWRITE_RULE [CL_Model_LfpReads_def]) >>
  simp [] >> strip_tac >> gvs [] >>
  `!psi. LENGTH (D.pars mm psi ++ D.ids mm psi) = caps.nparams + caps.nIdx` by
    (qpat_x_assum `CL_Model_LfpCaps _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_LfpCaps_def]) >>
     qpat_x_assum `!mm. mm < D.k ==> ?cv caps. _` (qspec_then `mm` mp_tac) >>
     simp [] >> strip_tac >> gvs []) >>
  `~CL_Expr_hasFvar ty /\ CL_Expr_looseBVarsBounded 0 ty /\ CL_Verify_ConstsBound env ty /\
   (!psi. ?ta ab u.
      CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta /\
      CL_Verify_denote (FST mp) env psi 0 ty = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
      LENGTH ab = caps.nparams + caps.nIdx /\
      (!rho. CL_Semantics_interp L rho ta = CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
             CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))))` by
    (Cases_on `CL_formerDefHeaded cv` >-
       (`!psi. CL_Model_Rules_RulesInputs L env (FST mp) psi` by
          (mp_tac (Q.SPEC `L` CL_Model_Rules_RulesInputs_ofSem) >> simp [] >>
           disch_then (qspecl_then [`env`,`mp`] mp_tac) >> simp []) >>
        mp_tac (Q.SPEC `L` CL_Model_familyTelescope_read) >> simp [] >>
        disch_then (qspecl_then [`env`,`mp`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`CL_Model_LfpDatum_member D mm`,`cv`,`caps`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`FF`,`ty`] mp_tac) >> simp []) >>
     `ty = cv.type` by (drule CL_familyTelescope_cases >> simp []) >>
     gvs [] >>
     `~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type /\
      CL_Verify_ConstsBound env cv.type` by metis_tac [familyRun_stored_type] >>
     simp [] >> gen_tac >>
     qpat_x_assum `!psi. ?ab u. _` (qspec_then `psi` strip_assume_tac) >>
     qexistsl_tac [`CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)`,`ab`,`u`] >>
     simp [] >> metis_tac [familyRun_type_read]) >>
  rw [CL_Model_FormerRead_def] >>
  qpat_x_assum `!psi. ?ta ab u. _` (qspec_then `psi` strip_assume_tac) >>
  qpat_x_assum `!psi. ?ta. _` (qspec_then `psi` strip_assume_tac) >>
  qexistsl_tac [`ab`,`u`] >> simp [] >> metis_tac [SOME_11]
QED
