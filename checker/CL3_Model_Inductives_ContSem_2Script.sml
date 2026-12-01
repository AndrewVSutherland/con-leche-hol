Theory CL3_Model_Inductives_ContSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis_Names CLT_SetTheory_Core CLT3_Kernel_Error
  CLT_Kernel_Expr CLT3_Kernel_Env CLT_Term_Syntax CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Semantics_NoBVar_1 CL3_Model_Inductives_FamilyRun_1
  CL3_Model_Inductives_FamilyRun_2 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_ContSem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ContCover  Model_Inductives_ContSem.lean:66 *)
Definition CL_Model_ContCover_def:
  CL_Model_ContCover (L:'V CL_SetTheory_ops) (env:CL_Env) mp (ctx:CL_NestCtx) <=>
    (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) /\
    (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       ~MEM n ctx.names ==>
       n <> CL_quotName ==>
       (?(D:'V CL_Model_LfpDatum). MEM D mp /\ (?(mm:num). mm < D.k /\ CL_Model_LfpDatum_member D mm = n))) /\
    (!(D:'V CL_Model_LfpDatum). MEM D mp ==> CL_Model_ContBlockOk env ctx D)
End

(* Lean: ConLeche.Model.ContCover.instRun  Model_Inductives_ContSem.lean:76 *)
Theorem CL_Model_ContCover_instRun:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(FF:num) (mm:num) (D:'V CL_Model_LfpDatum) (cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
             (!(hi:num) (key:CL_NestKey).
                key.cname = CL_Model_LfpDatum_member D mm ==>
                (!(nI:num) (cty:CL_Expr).
                   CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env hi key =
                     CL_Except_ok (nI, cty) ==>
                   (?(ty:CL_Expr).
                      CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps =
                        CL_Except_ok ty /\
                      CL_NestInstFacts ctx hi key cv.levelParams ty nI cty))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_ContCover _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_ContCover_def]) >>
  drule CL_nestInstType_inv >> strip_tac >>
  gvs [] >> qexists_tac `tyC` >> simp []
QED

(* Lean: ConLeche.Model.ContCover.idsLen  Model_Inductives_ContSem.lean:91 *)
Theorem CL_Model_ContCover_idsLen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(FF:num) (D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(mm:num).
                mm < D.k ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (nI:num) (cty:CL_Expr).
                      CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env hi
                        (<| cname := CL_Model_LfpDatum_member D mm ; lvls := us ; ds := ds |> : CL_NestKey) =
                        CL_Except_ok (nI, cty) ==>
                      LENGTH (D.params (CL_Level_substFn phi cv.levelParams us)) = LENGTH ds ==>
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                         LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) = nI)))))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_ContCover_instRun) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
  impl_tac >- simp [] >> disch_then (qspec_then `ctx` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`, `mm`, `D`, `cv`, `caps`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`hi`, `<| cname := CL_Model_LfpDatum_member D mm; lvls := us; ds := ds |> : CL_NestKey`] mp_tac) >>
  impl_tac >- simp [] >> disch_then (qspecl_then [`nI`, `cty`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_Model_FormerRead L env mp D mm ty` by metis_tac [CL_Model_familyRead] >>
  `LENGTH (D.pars mm (CL_Level_substFn phi cv.levelParams us)) = LENGTH ds` by
    (`CL_Model_LfpClause L (FST mp) D` by
       (qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
        qpat_x_assum `!d. MEM d (SND mp) ==> _` (qspec_then `D` mp_tac) >> simp []) >>
     qpat_x_assum `CL_Model_LfpClause _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     qpat_x_assum `!i. i < D.k ==> !psi. LENGTH (D.pars i psi) = _`
       (qspec_then `mm` mp_tac) >> simp []) >>
  mp_tac (Q.SPEC `L` CL_Model_n2_tower) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `phi`, `mp`] mp_tac) >>
  impl_tac >- simp [] >> disch_then (qspecl_then [`D`, `mm`, `ty`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ctx`, `hi`, `cv.levelParams`, `us`, `ds`, `nI`, `cty`,
                          `CL_Model_LfpDatum_member D mm`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `dsa` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> first_assum ACCEPT_TAC
QED
