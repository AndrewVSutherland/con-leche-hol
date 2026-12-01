Theory CL3_Model_Inductives_GenClsSem_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Interp CL_Verify_Denote_1 CL_Semantics_Sat_1 CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Verify_Denote_Lemmas_1 CL_Kernel_Name_1
  CLT_Verify_Level CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_2
  CL3_Model_Inductives_GenRecPreRun_3 CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_5
  CL3_Model_Inductives_GenRecPreRun_6 CL3_Model_Inductives_GenRecPreRun_7 CL3_Model_Inductives_GenRecPreRun_8
  CL3_Model_Inductives_GenRecPreRun_9 CL3_Model_Inductives_GenRecPreRun_10 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_GenRecParams_1
  CL3_Model_Inductives_GenRecParams_2 CL3_Model_Inductives_GenRecParams_3 CL3_Model_Inductives_GenRecParams_4
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_InstLevels_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Inductives_BlockRecTyShapeRun_1
  CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3
  CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5 CL3_Verify_Level_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Kernel_Inductives_BlockShape_1
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Kernel_CheckerBase_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_GenClsSem_1
  CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4
  CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7
  CL3_Model_Inductives_GenClsSem_8 CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality mem_findidx_el:
  !l k i (x:CL_Name).
    CL_List_findIdxQ_go (\y. y = x) l k = SOME i ==>
      k <= i /\ i - k < LENGTH l /\ EL (i - k) l = x
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [] >> strip_tac >>
  first_x_assum (qspecl_then [‘k + 1’,‘i’,‘x’] mp_tac) >> simp [] >> strip_tac >>
  ‘i - k = SUC (i - (k + 1))’ by decide_tac >> simp []
QED

Triviality mem_findidx_zero:
  !l i (x:CL_Name). CL_List_findIdxQ (\y. y = x) l = SOME i ==> i < LENGTH l /\ EL i l = x
Proof
  simp [CL_List_findIdxQ_def] >> metis_tac [mem_findidx_el, arithmeticTheory.SUB_0]
QED

Triviality mem_keyFrame:
  !(L:'V CL_SetTheory_ops) acval env psi n rp es (xs:'V list) rho.
    CL_SetTheory L /\ n <= rp /\ LENGTH xs = rp /\ LENGTH es = n /\
    (!i. i < n ==> ?ty. EL i es = CL_Expr_fvar i ty) ==>
    CL_Model_keyFrame L
      (MAP (\e. CL_Option_getD (CL_Verify_denote acval env psi rp e) CL_Term_instInhabitedTerm) es)
      rp (CL_Semantics_consList xs rho) = CL_Semantics_consList (TAKE n xs) rho
Proof
  rpt gen_tac >> strip_tac >>
  ‘(\j. CL_Semantics_consList xs rho (j + rp)) = rho’ by
    (rw [FUN_EQ_THM] >> metis_tac [CL_Semantics_consList_apply_add]) >>
  simp [CL_Model_keyFrame_def] >> AP_THM_TAC >> AP_TERM_TAC >>
  ONCE_REWRITE_TAC [LIST_EQ_REWRITE] >> simp [LENGTH_TAKE_EQ] >>
  rpt strip_tac >>
  rename1 ‘EL i (TAKE n xs)’ >>
  ‘i < LENGTH xs’ by decide_tac >>
  qpat_x_assum ‘!i. i < n ==> _’ (qspec_then ‘i’ mp_tac) >>
  simp [] >> strip_tac >>
  simp [EL_MAP, EL_TAKE, CL_Verify_denote_fvar, CL_Option_getD_def, CL_Semantics_interp_def] >>
  ‘rp - 1 - i < LENGTH xs’ by decide_tac >>
  ‘LENGTH xs - 1 - (rp - 1 - i) = i’ by decide_tac >>
  drule_then (qspecl_then [‘xs’,‘rho’,‘rp - 1 - i’] mp_tac) CL_Semantics_consList_getD_of_lt >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.genClsRd_mem  Model_Inductives_GenClsSem.lean:1224 *)
Theorem CL_Model_genClsRd_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nestedBit pos
            block
            out
            (FST R)
            (FST (SND R))
            (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped
            (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nestedBit pos
               block
               out
               R) ==>
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(pk:num -> CL_Model_BlockMemberPick) (uOfD:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (envI':CL_Env).
             CL_Model_BlockNamesOk (CL_Model_blockDataOf L pp pk uOfD ppsOf) (CL_BlockShape_formers pp) ==>
             CL_Model_BlockCtorsStage L FF (CL_Model_blockDataOf L pp pk uOfD ppsOf) (CL_BlockShape_lps pp)
               (CL_BlockShape_formers pp)
               pp
               isRec
               A
               envI' ==>
             CL_Model_BlockCtorsCore L envC (FST mpC) (CL_Model_blockDataOf L pp pk uOfD ppsOf)
               (CL_BlockShape_lps pp)
               (CL_BlockShape_formers pp)
               pp
               isRec
               A
               (CL_Model_blockDataOf L pp pk uOfD ppsOf).k ==>
             MEM (CL_Model_BlockData_toLfp (CL_Model_blockDataOf L pp pk uOfD ppsOf)) (SND mpC) ==>
             (!(c:num) (t:num).
                c < LENGTH (CL_tgtRs out) ==>
                (CL_Model_tgtMajor out c).member = SOME t ==>
                pp.nP <= CL_BlockShape_rulePrefixAt pp c ==>
                (?(cvS:CL_ConstantVal).
                   CL_Model_GenClsRd L envC mpC (CL_Model_blockDataOf L pp pk uOfD ppsOf) Dc mc cvc pp out c
                     cvS /\
                   (?(ty:CL_Expr).
                      CL_Model_FormerRead L envC mpC
                        (CL_Model_tgtClsD (CL_Model_blockDataOf L pp pk uOfD ppsOf) Dc out c)
                        (CL_Model_tgtClsM mc pp out c)
                        ty /\
                      CL_List_getD
                        (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nestedBit pos block out R).formerTys
                        (CL_Model_genClsOf (FST (SND R)) c)
                        CL_instInhabitedExpr =
                        CL_Expr_instantiateLevelParams cvS.levelParams (CL_Model_tgtMajor out c).lvls ty))))))
Proof
  rpt gen_tac >> rpt strip_tac >>
  ‘CL_Model_BlockMembersRun L envC (FST mpC) (CL_Model_blockDataOf L pp pk uOfD ppsOf) pp’ by
    (drule_then (qspecl_then [‘envC’,‘envI'’,‘pp’,‘mpC’] mp_tac) CL_Model_blockMembersRun_seam >>
     simp [] >> disch_then (qspecl_then [‘FF’,‘isRec’,‘A’,‘pk’,‘uOfD’,‘ppsOf’] mp_tac) >> simp []) >>
  ‘CL_Model_tgtClsD (CL_Model_blockDataOf L pp pk uOfD ppsOf) Dc out c =
    CL_Model_BlockData_toLfp (CL_Model_blockDataOf L pp pk uOfD ppsOf)’ by simp [CL_Model_tgtClsD_def] >>
  ‘CL_BlockShape_recTgtAt pp c = t’ by
    (drule CL_Model_genRun_recTgt >> disch_then (qspecl_then [‘c’,‘t’] mp_tac) >> simp []) >>
  ‘CL_Model_tgtClsM mc pp out c = t’ by simp [CL_Model_tgtClsM_def] >>
  ‘!psi. CL_Model_tgtClspsi cvc out psi c = psi’ by simp [CL_Model_tgtClspsi_def] >>
  drule CL_Model_genRun_at >> disch_then (qspec_then ‘c’ mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  ‘cls < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R))))))))’ by
    (drule CL_Model_genRun_cls_lt >> disch_then (qspec_then ‘c’ mp_tac) >> simp []) >>
  drule CL_Model_genRec_memberClass >> disch_then (qspecl_then [‘cls’,‘t’] mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  drule CL_Model_genRun_member >> disch_then (qspecl_then [‘cls’,‘t’] mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  drule CL_Model_genRun_former >> disch_then (qspec_then ‘cls’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  ‘(CL_Model_tgtMajor out c).ctors = CL_List_getD (CL_BlockShape_memberCtors pp) t [] /\
   (CL_Model_tgtMajor out c).nPc = pp.nP’ by
    (drule CL_Model_genRun_class >> disch_then (qspec_then ‘cls’ mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     fs [CL_ClassMajorRun_def] >>
     drule CL_targetMajorOf_run >> strip_tac >>
     ‘CL_Model_tgtMajor out c = M0 with nfs := nfs’ by
       (fs [CL_List_getD_def, CL_Option_getD_def, CL_TargetMajor_component_equality]) >>
     ‘M0.member = SOME t’ by
       (qpat_x_assum ‘CL_Model_tgtMajor out c = M0 with nfs := nfs’
         (mp_tac o AP_TERM “\(m:CL_TargetMajor). m.member”) >>
        SIMP_TAC (srw_ss()) [ASSUME “(CL_Model_tgtMajor out c).member = SOME t”]) >>

     qpat_x_assum ‘CL_Model_tgtMajor out c = M0 with nfs := nfs’ (fn th => PURE_REWRITE_TAC [th]) >>
     drule_all CL_TargetMajorRun_member_facts >> simp [CL_List_getD_def, CL_Option_getD_def] >>
     strip_tac >> fs []) >>
  qabbrev_tac ‘d = CL_Model_blockDataOf L pp pk uOfD ppsOf’ >>
  qpat_x_assum ‘CL_Model_tgtMajor out c = _’ (assume_tac o SYM) >>
  fs [] >>
  qpat_x_assum ‘CL_Model_BlockMembersRun _ _ _ _ _’ (fn th =>
    assume_tac th >> strip_assume_tac (REWRITE_RULE [CL_Model_BlockMembersRun_def] th)) >>
  ‘t < d.k’ by fs [CL_BlockShape_k_def] >>
  ‘?cvTa. oEL t (CL_BlockShape_formers pp) = SOME cvTa’ by simp [oEL_THM] >>
  ‘?cvT0. oEL 0 (CL_BlockShape_formers pp) = SOME cvT0’ by (simp [oEL_THM] >> decide_tac) >>
  ‘CL_List_getD (CL_BlockShape_formers pp) t CL_instInhabitedConstantVal = cvTa’ by
    fs [CL_List_getD_def, CL_Option_getD_def] >>
  ‘!psi. LENGTH (CL_Model_BlockData_params d psi) = d.nP’ by
    (qpat_x_assum ‘!m cv. oEL m (CL_BlockShape_formers pp) = SOME cv ==> _’
       (qspecl_then [‘0’,‘cvT0’] mp_tac) >>
     simp [CL_Model_FormerData_def, CL_Model_BlockData_params_def] >> strip_tac >>
     simp [LENGTH_TAKE_EQ]) >>
  qpat_x_assum ‘!m cv. oEL m (CL_BlockShape_formers pp) = SOME cv ==> _’
     (fn th => assume_tac th >> qspecl_then [‘t’,‘cvTa’] mp_tac th) >>
  simp [] >> strip_tac >>
  fs [CL_Model_FormerInEnv_def, CL_Model_FormerData_def] >>
  qpat_x_assum ‘CL_Model_FormerDeclared _ _ _ _ _’
    (MAP_EVERY assume_tac o List.filter (not o boolSyntax.is_disj o concl) o
     CONJUNCTS o REWRITE_RULE [CL_Model_FormerDeclared_def]) >>
  ‘cvS.levelParams = CL_BlockShape_lps pp’ by fs [] >>
  ‘(CL_Model_tgtMajor out c).lvls = MAP CL_Level_param (CL_BlockShape_lps pp)’ by fs [] >>
  ‘CL_Model_BlockData_memberName d t = (CL_Model_tgtMajor out c).ind’ by
    (qpat_x_assum ‘CL_List_findIdxQ _ _ = SOME t’ (mp_tac o MATCH_MP mem_findidx_zero) >>
     simp [CL_Model_BlockData_memberName_def, Abbr ‘d’, CL_Model_blockDataOf_def,
           CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def, CL_List_getD_def,
           CL_Option_getD_def, oEL_THM]) >>
  ‘!psi. CL_Level_substFn psi cvS.levelParams (CL_Model_tgtMajor out c).lvls = psi’ by
    simp [FUN_EQ_THM, CL_Level_substFn_map_param] >>
  ‘LENGTH (FST (SND (SND R))).params = pp.nP’ by
    fs [CL_ClassGenScoped_def, CL_GenRecRun_g_def, CL_genRecGen_def] >>
  ‘LENGTH (CL_Model_tgtMajor out c).ds = pp.nP’ by fs [LENGTH_TAKE_EQ] >>
  ‘!i. i < pp.nP ==> ?ty. EL i (CL_Model_tgtMajor out c).ds = CL_Expr_fvar i ty’ by
    (qpat_x_assum ‘CL_ClassGenScoped _’ (mp_tac o REWRITE_RULE [CL_ClassGenScoped_def,
       CL_GenRecRun_g_def, CL_genRecGen_def]) >>
     simp [] >> strip_tac >> rpt strip_tac >>
     first_x_assum (qspecl_then [‘i’,‘EL i (FST (SND (SND R))).params’] mp_tac) >>
     ‘i < LENGTH (FST (SND (SND R))).params’ by fs [] >>
     fs [oEL_THM, EL_TAKE] >> metis_tac []) >>
  ‘!x. MEM x (CL_Model_tgtMajor out c).ds ==> CL_ScB pp.nP x’ by
    (qpat_x_assum ‘CL_ClassGenScoped _’ (mp_tac o REWRITE_RULE [CL_ClassGenScoped_def,
       CL_GenRecRun_g_def, CL_genRecGen_def]) >> fs [] >> metis_tac []) >>
  ‘!psi. CL_Verify_DenoteSpine (FST mpC) envC psi (CL_Model_tgtRP pp c)
     (CL_Model_tgtMajor out c).ds (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)’ by
    (gen_tac >>
     ‘?w. CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt pp c)
             (CL_Expr_mkAppN (CL_Expr_const (CL_Model_tgtMajor out c).ind (CL_Model_tgtMajor out c).lvls)
                (CL_Model_tgtMajor out c).ds) = SOME w’ by
       (drule_then (qspecl_then [‘FF’,‘envI’,‘envC’,‘pp’,‘nestedBit’,‘pos’,‘block’,‘out’,‘R’] mp_tac)
          CL_Model_genCls_inst_graded >> simp [] >>
        disch_then (qspec_then ‘mpC’ mp_tac) >> simp [] >>
        disch_then (qspecl_then [‘psi’,‘c’] mp_tac) >> simp [] >> strip_tac >> metis_tac []) >>
     drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
     drule_then SUBST_ALL_TAC CL_Model_denoteSpine_eq_map >>
     fs [CL_Model_tgtOutDsa_def, CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >> gvs []) >>
  ‘!psi rho xs. LENGTH xs = CL_Model_tgtRP pp c ==>
     CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
       (CL_Semantics_consList xs rho) = CL_Semantics_consList (TAKE d.nP xs) rho’ by
    (rpt strip_tac >> simp [CL_Model_tgtOutDsa_def] >> irule mem_keyFrame >>
     simp [CL_Model_tgtRP_def, GSYM CL_BlockShape_rulePrefixAt_def] >> gvs [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def]) >>
  ‘!psi rho xs. CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
     CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs)’ by
    (drule_then (qspecl_then [‘FF’,‘envI’,‘envC’,‘pp’,‘nestedBit’,‘pos’,‘block’,‘out’,‘mpC’] mp_tac)
        CL_Model_genParams_fit_run >> simp [] >>
     disch_then (qspec_then ‘R’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘d’ mp_tac) >> simp [] >>
     disch_then (qspec_then ‘c’ mp_tac) >> simp []) >>
  ‘?r. oEL c (CL_tgtRs out) = SOME r’ by simp [oEL_THM] >>
  ‘!psi. LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) = CL_Model_tgtRP pp c’ by
    (simp [CL_Model_tgtRP_def, GSYM CL_BlockShape_rulePrefixAt_def] >>
     metis_tac [CL_Model_blockRulePdomsAV_length]) >>
  ‘CL_Model_tgtClsNIdx d pp out c = (CL_Model_tgtMajor out c).nIdx’ by
    (drule_then (qspecl_then [‘FF’,‘envI’,‘envC’,‘pp’,‘nestedBit’,‘pos’,‘block’,‘out’,‘d’,‘R’] mp_tac)
        CL_Model_genRun_nIdx >> simp [] >>
     disch_then (qspecl_then [‘pk’,‘uOfD’,‘ppsOf’] mp_tac) >> simp [Abbr ‘d’] >>
     disch_then (qspec_then ‘c’ mp_tac) >> simp []) >>
  ‘!psi. LENGTH (CL_Model_BlockData_IdsM d t psi) = (CL_Model_tgtMajor out c).nIdx’ by
    metis_tac [CL_Model_blockMembers_IdsM_length] >>

  ‘d.ctorsM t = (CL_Model_tgtMajor out c).ctors’ by
    simp [Abbr ‘d’, CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def] >>
  ‘CL_Env_findQ envC (CL_Model_tgtMajor out c).ind = SOME (CL_ConstantInfo_indInfo cvS caps)’ by
    (qpat_x_assum ‘!m cv. oEL m (CL_BlockShape_formers pp) = SOME cv ==> _’
       (qspecl_then [‘t’,‘cvTa’] mp_tac) >> simp [] >> strip_tac >> gvs []) >>
  ‘ALL_DISTINCT d.memberNames /\ LENGTH d.memberNames = d.k /\ ALL_DISTINCT cvS.levelParams’ by
    (fs [CL_Model_LfpCover_def] >>
     ‘CL_Model_LfpOwn envC (CL_Model_BlockData_toLfp d)’ by simp [] >>
     qpat_x_assum ‘CL_Model_LfpOwn _ _’ (mp_tac o REWRITE_RULE [CL_Model_LfpOwn_def]) >>
     simp [CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_member_def, GSYM CL_Model_BlockData_memberName_def] >>
     strip_tac >>
     qpat_x_assum ‘!m. m < LENGTH pp.members ==> ?(cv:CL_ConstantVal) caps. _ /\ ALL_DISTINCT cv.levelParams’
       (qspec_then ‘t’ mp_tac) >> simp [] >> strip_tac >> gvs [CL_Model_BlockData_toLfp_def] >>
     qpat_x_assum ‘!D. MEM D (SND mpC) ==> ALL_DISTINCT D.names’
       (qspec_then ‘CL_Model_BlockData_toLfp d’ mp_tac) >>
     qpat_x_assum ‘!D. MEM D (SND mpC) ==> LENGTH D.names = D.k’
       (qspec_then ‘CL_Model_BlockData_toLfp d’ mp_tac) >> simp [CL_Model_BlockData_toLfp_def]) >>
  ‘!(j:num) ctor. oEL j (CL_Model_tgtMajor out c).ctors = SOME ctor ==>
      j < LENGTH (d.ctorsM t) /\
      (?iT. CL_Env_findQ envC (FST (CL_List_getD (d.ctorsM t) j (CL_instInhabitedConstantVal,0))).name =
            SOME (CL_ConstantInfo_ctorInfo (FST ctor) pp.nP (SND ctor) iT)) /\
      (FST ctor).levelParams = cvS.levelParams’ by
    (rpt gen_tac >> strip_tac >>
     ‘oEL j (d.ctorsM t) = SOME ctor’ by metis_tac [] >>
     ‘j < LENGTH (d.ctorsM t)’ by
       (qpat_x_assum ‘oEL j (d.ctorsM t) = SOME ctor’
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [oEL_EQ_EL])) >>
     ‘CL_List_getD (d.ctorsM t) j (CL_instInhabitedConstantVal,0) = ctor’ by
       simp [CL_List_getD_def, CL_Option_getD_def] >>
     qpat_x_assum ‘CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _’
       (mp_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
     strip_tac >>
     qpat_x_assum ‘!m. m < LENGTH pp.members ==> !j ctor. oEL j (d.ctorsM m) = SOME ctor ==> _’
       (qspec_then ‘t’ mp_tac) >>
     impl_tac >- fs [] >>
     disch_then (qspecl_then [‘j’,‘ctor’] (fn th =>
       qpat_x_assum ‘oEL j (d.ctorsM t) = SOME ctor’ (strip_assume_tac o MATCH_MP th))) >>
     simp [] >> qexists_tac ‘CL_Model_BlockData_memberName d t’ >> simp []) >>
  ‘!mm. mm < d.k ==> ?cv caps.
    CL_Env_findQ envC (CL_Model_BlockData_memberName d mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
    cv.levelParams = cvS.levelParams’ by
    (rpt strip_tac >>
     qpat_x_assum ‘CL_Model_BlockMembersRun _ _ _ _ _’
       (mp_tac o REWRITE_RULE [CL_Model_BlockMembersRun_def]) >> strip_tac >>
     qpat_x_assum ‘!m cv. oEL m (CL_BlockShape_formers pp) = SOME cv ==> _’
       (qspec_then ‘mm’ mp_tac) >>
     disch_then (qspec_then ‘EL mm (CL_BlockShape_formers pp)’ mp_tac) >>
     fs [oEL_THM, CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >>
     metis_tac []) >>
  ‘!psi rho xs. CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
    CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
      (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
        (CL_Semantics_consList xs rho))’ by
    (rpt strip_tac >>
     ‘LENGTH xs = CL_Model_tgtRP pp c’ by metis_tac [CL_Semantics_SpineFit_length_eq] >>
     simp [] >>
     drule_then (qspecl_then [‘CL_Model_BlockData_params d psi’,‘TAKE d.nP xs’,‘[]’,‘rho’] mp_tac)
        CL_Model_sat_of_spineFit >> simp [CL_Semantics_Sat_nil]) >>
  ‘!x. MEM x (CL_Model_tgtMajor out c).ds ==> CL_Expr_WScoped pp.nP x /\ CL_Expr_looseBVarsBounded 0 x’ by
    fs [CL_ScB_def] >>
  qexists_tac ‘cvS’ >> conj_tac
  >- (simp [CL_Model_GenClsRd_def, CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_member_def,
            GSYM CL_Model_BlockData_memberName_def, CL_Model_tgtClsG_def, CL_Model_tgtClsFr_def,
            CL_targetCtorAt_def, CL_Expr_instantiateLevelParams_self] >>
      rpt conj_tac >>
      TRY (qexists_tac ‘caps’ >> first_assum ACCEPT_TAC) >>
      TRY (rpt strip_tac >> first_assum ACCEPT_TAC) >>
      TRY (rpt gen_tac >> eq_tac >> strip_tac >> simp []) >>
      TRY (rpt strip_tac >> gvs []) >>
      TRY (qpat_x_assum ‘MEM (CL_Model_BlockData_toLfp d) _’
             (mp_tac o REWRITE_RULE [CL_Model_BlockData_toLfp_def]) >> simp []) >>
      TRY (qpat_x_assum ‘!i (x:CL_ConstantVal#num). oEL i _ = SOME x ==> _’
             (qspecl_then [‘j’,‘ctor’] mp_tac) >> simp [])) >>
  qexists_tac ‘cvTa.type’ >> conj_tac
  >- (simp [CL_Model_FormerRead_def, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_IdsM_def,
        CL_Model_BlockData_w_def, CL_Verify_constsBound_of_constsResolve, CL_Expr_instantiateLevelParams_self] >>
      gen_tac >> qexistsl_tac [‘d.ppsM t psi’,‘CL_Level_eval psi d.resSort’] >>
      simp [CL_Model_WellDenotedTy_def, CL_Semantics_IsTy_mkPisAV_sort]) >>
  fs [CL_classFormerTy_CheckM_def, CL_Expr_instantiateLevelParams_self] >> gvs []
QED
