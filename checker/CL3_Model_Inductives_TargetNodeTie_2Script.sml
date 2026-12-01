Theory CL3_Model_Inductives_TargetNodeTie_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Interp
  CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT_Verify_Level
  CLT_Verify_Shift CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Verify_Level_2 CLT3_Kernel_Env
  CLT_Kernel_Level CL3_Model_Inductives_BlockHoleRead_1 CL3_Model_Inductives_BlockHoleRead_2
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_TargetNodeRb_1 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
  CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_TargetDefeqTie_1
  CL3_Model_Inductives_TargetDefeqTie_2 CL3_Model_Inductives_TargetDefeqTie_3
  CL3_Verify_Inductives_ClassMatchRun_1 CL3_Verify_Inductives_ClassMatchRun_2 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_TargetNodeTie_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtNodeTie  Model_Inductives_TargetNodeTie.lean:187 *)
Theorem CL_Model_tgtNodeTie:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L envC (SND mpC) ex ==>
          (!(D0:'V CL_Model_LfpDatum) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (ctx:CL_NestCtx) (t:CL_PosTree) (c:num) (FF:num) (formerTys:CL_Expr list).
             CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c) ==>
             Dc c = CL_Model_lfpSel L envC mpC D0 (CL_Model_tgtMajor out c).ind ==>
             CL_Model_NodeMajor FF envC p formerTys ctx (CL_Model_tgtMajor out c) t ==>
             MAP
               (\(x:CL_Expr).
                  CL_Semantics_interp L (CL_Semantics_consList xs rho)
                    (CL_Option_getD (CL_Verify_denote (FST mpC) envC psi (CL_Model_tgtRP p c) x)
                       CL_Term_instInhabitedTerm))
               (CL_Model_tgtMajor out c).ds =
               MAP
                 (\(x:CL_Expr).
                    CL_Semantics_interp L (CL_Semantics_consList xs rho)
                      (CL_Option_getD (CL_Verify_denote (FST mpC) envC psi (CL_Model_tgtRP p c) x)
                         CL_Term_instInhabitedTerm))
                 (MAP (CL_Model_nodeRb ctx (CL_PosTree_occ t)) (CL_PosTree_key t).ds) ==>
             (?(D:'V CL_Model_LfpDatum).
                MEM D (SND mpC) /\
                MEM (CL_PosTree_key t).cname D.names /\
                MEM (CL_Model_tgtMajor out c).ind D.names) ==>
             CL_Model_lpsOf envC (CL_PosTree_key t).cname =
               CL_Model_lpsOf envC (CL_Model_tgtMajor out c).ind ==>
             CL_Model_NodeHolesRead (FST mpC) envC ctx (CL_PosTree_occ t) ==>
             (!(x:CL_Expr).
                MEM x (CL_PosTree_key t).ds ==>
                CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))) x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mpC) envC psi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t)))
                  (CL_PosTree_key t).ds
                  dsa ==>
                ctx.nP <= CL_Model_tgtRP p c ==>
                LENGTH xs = CL_Model_tgtRP p c ==>
                CL_Model_tgtClsD d Dc out c = CL_Model_lfpSel L envC mpC D0 (CL_PosTree_key t).cname /\
                CL_Model_tgtClspsi cvc out psi c = CL_Model_nodepsi envC psi t /\
                CL_Model_tgtClsFr L d (FST mpC) envC p out psi rho xs c =
                  CL_Model_nodeFr L (FST mpC) envC ctx psi rho xs t))))
Proof
  rpt strip_tac >>
  fs [CL_Model_NodeMajor_def, CL_Model_ClassMatches_def] >>
  simp [CL_Model_tgtClsD_def, CL_Model_tgtClspsi_def, CL_Model_tgtClsFr_def] >>
  rpt conj_tac
  >- metis_tac [CL_Model_lfpSel_eq_of_mem]
  >- (fs [CL_Model_TgtOutCls_def] >>
      simp [CL_Model_nodepsi_def, CL_Model_lpsOf_def,
            CL_ConstantInfo_toConstantVal_def] >>
      irule CL_Level_substFn_congr >>
      metis_tac [CL_Level_isEquivList_sound, CL_targetClassMatch_true])
  >- (simp [CL_Model_tgtOutDsa_def, CL_Model_nodeFr_def] >>
      drule CL_Model_denoteSpine_eq_map >> disch_then (SUBST1_TAC o SYM) >>
      qabbrev_tac `ds = (CL_PosTree_key t).ds` >>
      qabbrev_tac `occ = CL_PosTree_occ t` >>
      qabbrev_tac `rP = CL_Model_tgtRP p c` >>
      qabbrev_tac `sigma = CL_Semantics_consList xs rho` >>
      qabbrev_tac `readTerm = \x. CL_Option_getD
          (CL_Verify_denote (FST mpC) envC psi rP x) CL_Term_instInhabitedTerm` >>
      `CL_Model_keyFrame L (MAP readTerm (CL_Model_tgtMajor out c).ds) rP sigma =
       CL_Model_keyFrame L (MAP readTerm (MAP (CL_Model_nodeRb ctx occ) ds)) rP sigma`
        by (irule CL_Model_keyFrame_eq_of_params >>
            fs [MAP_MAP_o, combinTheory.o_DEF, Abbr `readTerm`]) >>
      asm_rewrite_tac [] >>
      `CL_Model_keyFrame L (MAP readTerm (MAP (CL_Model_nodeRb ctx occ) ds)) rP sigma =
       CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH occ))
         (CL_Semantics_substE L
            (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
               (CL_Model_nodeImgX L envC (FST mpC) psi ctx occ rP)) 0 sigma)`
        by (simp [Abbr `readTerm`] >> irule CL_Model_keyFrame_readback >>
            rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            TRY (qexists_tac `ds` >> simp [CL_Model_erasedEqL_refl]) >>
            metis_tac [CL_Model_NodeHolesRead_hs]) >>
      asm_rewrite_tac [] >>
      AP_TERM_TAC >>
      qpat_x_assum `LENGTH xs = rP` (SUBST_ALL_TAC o SYM) >>
      simp [Abbr `sigma`] >>
      irule CL_Model_substE_nodeImgX_trueVal >> simp [])
QED
