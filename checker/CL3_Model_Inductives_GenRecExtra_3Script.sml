Theory CL3_Model_Inductives_GenRecExtra_3
Ancestors
  list option arithmetic words integer finite_map pred_set gcd string rich_list
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3TeleS
  CLT_Model_Env_Laws CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_Kernel_Level CLT_SetModel_Tower CLT_SetTheory_Core CLT_Verify_EnvWF
  CLT_Model_Env_EnvModel CLT_Verify_Denote CLT3_Kernel_Inductives_BlockShape
  CL_Verify_EnvWF_1 CL_Model_Env_Laws_1 CL3_Model_Env_Laws_1
  CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Model_Reading_Levels_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_9
  CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_RecRulesCons_1 CL3_Verify_EnvWF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val genrec3_intro =
  rpt (gen_tac ORELSE (fn (g as (_, w)) => if is_imp_only w then strip_tac g else NO_TAC g));

Theorem genrec3_find_constWF[local]:
  CL_Model_EnvModel L env m /\ CL_Env_findQ env n = SOME ci ==>
  CL_ConstWF env ci
Proof
  strip_tac >> drule CL_Env_findQ_mem >> strip_tac >>
  fs [CL_Model_EnvModel_def, CL_EnvWF_def]
QED

(* Lean: ConLeche.Model.famNZ_lfp_ne_zero  Model_Inductives_GenRecExtra.lean:265 *)
Theorem CL_Model_famNZ_lfp_ne_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(psi:CL_Name -> num) (rhop:num -> 'V) (is:'V list).
                CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
                CL_Semantics_SpineFit L rhop (D.ids mm psi) is ==>
                (!(cvj:CL_ConstantVal) (phi:CL_Name -> num) (us:CL_Level list).
                   (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT, caps) ==>
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cvT caps) /\
                      (!(q:CL_Name).
                         MEM q cvT.levelParams ==> CL_Level_substFn phi cvT.levelParams us q = psi q)) ==>
                   CL_Model_FamNZ L (FST mp) env phi cvj us ==>
                   D.w psi <> 0)))))
Proof
  genrec3_intro >>
  qpat_x_assum `CL_Model_FamNZ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_FamNZ_def]) >>
  qpat_x_assum `!cvT caps. _` (qspecl_then [`cvT`, `caps`] mp_tac) >>
  simp [] >> strip_tac >>
  `CL_Model_LfpClause L (FST mp) D /\ CL_Model_LfpCaps L env D /\ CL_Model_LfpReads L (FST mp) env D` by
    (qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     strip_tac >> first_x_assum (qspec_then `D` mp_tac) >> simp []) >>
  `(!p. D.w p = 0 ==> CL_PropWhen_holds p (CL_formerZ cvT)) /\
   (!p. LENGTH (D.pars mm p ++ D.ids mm p) = caps.nparams + caps.nIdx)` by
    (qpat_x_assum `CL_Model_LfpCaps _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpCaps_def]) >>
     disch_then (mp_tac o Q.SPEC `mm` o CONJUNCT1) >> simp [])
  >- (`D.w (CL_Level_substFn phi cvT.levelParams us) = D.w psi` by
        (qpat_x_assum `CL_Model_LfpReads _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpReads_def]) >>
         disch_then (qspec_then `mm` mp_tac) >> simp [] >> strip_tac >>
         qpat_x_assum `!p1 p2. _ ==> D.w p1 = D.w p2`
           (qspecl_then [`CL_Level_substFn phi cvT.levelParams us`, `psi`] mp_tac) >> simp []) >>
      fs [CL_formerNeverZero_def] >>
      drule CL_Model_holds_false_of_isNever >>
      disch_then (qspec_then `phi` assume_tac) >> metis_tac [])
  >> `?ta. CL_Verify_denote (FST mp) env psi 0 cvT.type = SOME ta /\
          !rho. CL_Semantics_interp L rho ta =
                CL_Semantics_interp L rho
                   (CL_Semantics_mkPisAV (D.pars mm psi ++ D.ids mm psi) (CL_Term_Term_sort (D.w psi)))` by
     (qpat_x_assum `CL_Model_LfpReads _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpReads_def]) >>
      disch_then (qspec_then `mm` mp_tac) >> simp [] >> strip_tac >>
      qpat_x_assum `!p. ?ta. CL_Verify_denote _ _ p 0 _ = SOME ta /\ _`
        (qspec_then `psi` strip_assume_tac) >> metis_tac []) >>
  `CL_Expr_allLevelParamsDefined cvT.levelParams cvT.type` by
    (drule_all genrec3_find_constWF >> simp [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Model_AcvalParamsAt env (FST mp)` by
    fs [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def] >>
  `CL_Verify_denote (FST mp) env (CL_Level_substFn phi cvT.levelParams us) 0 cvT.type =
   CL_Verify_denote (FST mp) env psi 0 cvT.type` by
    (qpat_x_assum `CL_SetTheory L` (irule o MATCH_MP CL_Model_denote_params_ext) >>
     simp [] >> qexists_tac `cvT.levelParams` >> simp []) >>
  `CL_Verify_denote (FST mp) env phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) = SOME ta` by
    simp [CL_Model_denote_instLevels] >>
  `CL_Semantics_Sat L (REVERSE (D.pars mm psi)) rhop` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     strip_tac >> metis_tac []) >>
  `CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH (D.pars mm psi)) 0 rhop)
      (D.pars mm psi) (CL_Semantics_frameIdx (LENGTH (D.pars mm psi)) rhop)` by
    (irule CL_Model_spineFit_frameIdx_of_sat >> simp []) >>
  `CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH (D.pars mm psi)) 0 rhop)
      (D.pars mm psi ++ D.ids mm psi)
      (CL_Semantics_frameIdx (LENGTH (D.pars mm psi)) rhop ++ is)` by
    (irule CL_Semantics_SpineFit_append >> simp [CL_Semantics_consList_frameIdx]) >>
  irule CL_Semantics_sort_ne_zero_of_walk >>
  qexistsl_tac [`L`, `D.pars mm psi ++ D.ids mm psi`,
                `CL_Semantics_shiftE (LENGTH (D.pars mm psi)) 0 rhop`,
                `CL_Semantics_frameIdx (LENGTH (D.pars mm psi)) rhop ++ is`, `w`] >>
  simp [] >>
  qpat_x_assum `!ta. CL_Verify_denote _ _ _ _ _ = SOME ta ==> _`
    (qspec_then `ta` mp_tac) >>
  simp [] >>
  disch_then (qspec_then `CL_Semantics_shiftE (LENGTH (D.pars mm psi)) 0 rhop` mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.famNZ_of_recStage  Model_Inductives_GenRecExtra.lean:321 *)
Theorem CL_Model_famNZ_of_recStage:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(Rr:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR Rr q 0 rs envC) m3 ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
          (!(psi:CL_Name -> num) (e:CL_Expr) (ta:CL_Term_Term).
             CL_Verify_ConstsBound envC e ==>
             CL_Verify_denote (FST mpC) envC psi 0 e = SOME ta ==>
             CL_Verify_denote m3 (CL_consBlockRecsR Rr q 0 rs envC) psi 0 e = SOME ta) ==>
          (!(c:CL_Name) (cvj:CL_ConstantVal) (a:num) (b:num) (iT:CL_Name).
             CL_Env_findQ envC c = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
             (!(phi:CL_Name -> num) (us:CL_Level list).
                CL_Model_FamNZ L m3 (CL_consBlockRecsR Rr q 0 rs envC) phi cvj us ==>
                CL_Model_FamNZ L (FST mpC) envC phi cvj us))))
Proof
  genrec3_intro >>
  `CL_Expr_constsResolve envC cvj.type` by
    (drule_all genrec3_find_constWF >> simp [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]) >>
  qpat_x_assum `CL_SetTheory L` (qspecl_then [`FST mpC`,`m3`,`envC`,`CL_consBlockRecsR Rr q 0 rs envC`,
                   `phi`,`cvj`,`cvj`,`us`] irule o MATCH_MP CL_Model_FamNZ_congr) >>
  qexistsl_tac [`Rr`,`m3`,`q`,`rs`] >>
  simp [] >> conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> simp [] >>
      drule CL_Model_ctorFamily_find >> strip_tac >>
      drule CL_Env_findQ_mem >> strip_tac >>
      `CL_EnvWF envC` by fs [CL_Model_EnvModel_def] >>
      drule_all CL_Model_constsBound_instType >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  irule CL_Model_ctorFamily_consBlockRecsR_of_isSome >>
  metis_tac [CL_Expr_findQ_isSome_of_piResult_getAppFn_const]
QED
