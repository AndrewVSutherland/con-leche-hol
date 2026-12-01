Theory CL3_Model_Inductives_TargetClass_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_Kernel_ExprOps CLT_Verify_Denote CL_Kernel_Name_1 CLT3_Kernel_Error CLT_Kernel_Level
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Env CLT3_Kernel_ExprOps CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Verify_EnvBound_1
  CL3_Model_Inductives_TargetClass_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TgtOutCls  Model_Inductives_TargetClass.lean:59 *)
Definition CL_Model_TgtOutCls_def:
  CL_Model_TgtOutCls (L:'V CL_SetTheory_ops) (env:CL_Env) mp (M:CL_TargetMajor) (D:'V CL_Model_LfpDatum)
    (mm:num)
    (cvI:CL_ConstantVal) <=>
    MEM D mp /\
    mm < D.k /\
    CL_Model_LfpDatum_member D mm = M.ind /\
    (?(caps:CL_IndCaps). CL_Env_findQ env M.ind = SOME (CL_ConstantInfo_indInfo cvI caps)) /\
    ALL_DISTINCT cvI.levelParams /\
    ALL_DISTINCT D.names /\
    LENGTH D.names = D.k /\
    LENGTH M.ctors = D.nctors mm /\
    (!(j:num).
       j < LENGTH M.ctors ==>
       (?(iT:CL_Name).
          CL_Env_findQ env (D.ctorName mm j) =
            SOME (CL_ConstantInfo_ctorInfo (FST (EL j M.ctors)) M.nPc (SND (EL j M.ctors)) iT)))
End

(* Lean: ConLeche.Model.TgtOutCls.ctor_at  Model_Inductives_TargetClass.lean:78 *)
Theorem CL_Model_TgtOutCls_ctor_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(M:CL_TargetMajor) (D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
          CL_Model_TgtOutCls L env (SND mp) M D mm cvI ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i M.ctors = SOME ctor ==>
             i < D.nctors mm /\
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName mm i) =
                  SOME (CL_ConstantInfo_ctorInfo (FST ctor) M.nPc (SND ctor) iT)) /\
             cvI.levelParams = (FST ctor).levelParams /\
             (!(mm':num).
                mm' < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                     SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = (FST ctor).levelParams)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> simp [CL_Model_TgtOutCls_def] >> strip_tac >>
  rpt gen_tac >> simp [oEL_EQ_EL] >> strip_tac >>
  ‘i < D.nctors mm’ by metis_tac [] >>
  ‘?iT. CL_Env_findQ env (D.ctorName mm i) =
       SOME (CL_ConstantInfo_ctorInfo (FST ctor) M.nPc (SND ctor) iT)’ by metis_tac [] >>
  ‘CL_Model_LfpCtorReads L (FST mp) env D’ by
    (fs [CL_Model_EnvModelM_def] >> metis_tac []) >>
  qpat_x_assum ‘CL_Model_LfpCtorReads _ _ _ _’ mp_tac >>
  simp [CL_Model_LfpCtorReads_def] >> strip_tac >>
  qpat_x_assum ‘!c. c < D.k ==> !j. j < D.nctors c ==> _’
    (qspec_then ‘mm’ mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspec_then ‘i’ mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  ‘cv = FST ctor’ by metis_tac [optionTheory.SOME_11, CL_ConstantInfo_11] >>
  conj_tac
  >- (qpat_x_assum ‘!m. m < D.k ==> ?cvm caps. _ /\ cvm.levelParams = cv.levelParams’
        (qspec_then ‘mm’ mp_tac) >>
      asm_rewrite_tac [] >> strip_tac >>
      metis_tac [optionTheory.SOME_11, CL_ConstantInfo_11]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.lfpNamesOf  Model_Inductives_TargetClass.lean:118 *)
Definition CL_Model_lfpNamesOf_def:
  (CL_Model_lfpNamesOf : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_Name -> CL_Name list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (n:CL_Name) =
    if ?(D:'V CL_Model_LfpDatum). MEM D (SND mp) /\ MEM n D.names then
      (@(x:'V CL_Model_LfpDatum). MEM x (SND mp) /\ MEM n x.names).names
    else
      []
End

(* Lean: ConLeche.Model.lfpSel  Model_Inductives_TargetClass.lean:123 *)
Definition CL_Model_lfpSel_def:
  (CL_Model_lfpSel : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> 'V CL_Model_LfpDatum -> CL_Name -> 'V CL_Model_LfpDatum)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (D0:'V CL_Model_LfpDatum)
    (n:CL_Name) =
    if ?(D:'V CL_Model_LfpDatum). MEM D (SND mp) /\ D.names = CL_Model_lfpNamesOf L env mp n then
      @(x:'V CL_Model_LfpDatum). MEM x (SND mp) /\ x.names = CL_Model_lfpNamesOf L env mp n
    else
      D0
End

(* Lean: ConLeche.Model.lfp_mem_names  Model_Inductives_TargetClass.lean:131 *)
Theorem CL_Model_lfp_mem_names:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(n:CL_Name). MEM n D.names ==> (?(mm:num). mm < D.k /\ CL_Model_LfpDatum_member D mm = n)))))
Proof
  rpt strip_tac >>
  ‘LENGTH D.names = D.k’ by fs [CL_Model_LfpCover_def] >>
  qpat_x_assum ‘MEM n D.names’ mp_tac >> rewrite_tac [MEM_EL] >>
  strip_tac >> Q.RENAME_TAC [‘i < LENGTH D.names’] >> qexists_tac ‘i’ >>
  fs [CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.lfp_names_all  Model_Inductives_TargetClass.lean:140 *)
Theorem CL_Model_lfp_names_all:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(n:CL_Name).
                MEM n D.names ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==> D.names = caps.all)))))
Proof
  rpt strip_tac >>
  ‘?mm. mm < D.k /\ CL_Model_LfpDatum_member D mm = n’ by
    metis_tac [CL_Model_lfp_mem_names] >>
  fs [CL_Model_LfpCover_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.lfpNamesOf_of_mem  Model_Inductives_TargetClass.lean:149 *)
Theorem CL_Model_lfpNamesOf_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(n:CL_Name).
                MEM n D.names ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   CL_Model_lfpNamesOf L env mp n = caps.all)))))
Proof
  rpt strip_tac >>
  Q.SUBGOAL_THEN ‘?D. MEM D (SND mp) /\ MEM n D.names’
    (fn th => ASSUME_TAC th >> STRIP_ASSUME_TAC (SELECT_RULE th))
  >- metis_tac [] >>
  asm_simp_tac bool_ss [CL_Model_lfpNamesOf_def] >>
  metis_tac [CL_Model_lfp_names_all]
QED

(* Lean: ConLeche.Model.lfp_cover_mem  Model_Inductives_TargetClass.lean:162 *)
Theorem CL_Model_lfp_cover_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
             ~MEM n ex ==>
             n <> CL_quotName ==>
             (?(D:'V CL_Model_LfpDatum). MEM D (SND mp) /\ MEM n D.names))))
Proof
  rpt strip_tac >>
  ‘?D mm. MEM D (SND mp) /\ mm < D.k /\ CL_Model_LfpDatum_member D mm = n’ by
    (fs [CL_Model_LfpCover_def] >> metis_tac []) >>
  qexists_tac ‘D’ >> asm_rewrite_tac [MEM_EL] >>
  qexists_tac ‘mm’ >>
  ‘LENGTH D.names = D.k’ by fs [CL_Model_LfpCover_def] >>
  qpat_x_assum ‘CL_Model_LfpDatum_member D mm = n’ mp_tac >>
  asm_simp_tac (srw_ss()) [CL_Model_LfpDatum_member_def, CL_List_getD_def,
    CL_Option_getD_def, oEL_THM] >> metis_tac []
QED

(* Lean: ConLeche.Model.lfpSel_spec  Model_Inductives_TargetClass.lean:173 *)
Theorem CL_Model_lfpSel_spec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D0:'V CL_Model_LfpDatum) (D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(n:CL_Name).
                MEM n D.names ==>
                (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                   MEM (CL_Model_lfpSel L env mp D0 n) (SND mp) /\
                   (CL_Model_lfpSel L env mp D0 n).names = caps.all /\
                   MEM n (CL_Model_lfpSel L env mp D0 n).names)))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  ‘D.names = caps.all’ by metis_tac [CL_Model_lfp_names_all] >>
  ‘CL_Model_lfpNamesOf L env mp n = caps.all’ by metis_tac [CL_Model_lfpNamesOf_of_mem] >>
  Q.SUBGOAL_THEN ‘?A. MEM A (SND mp) /\ A.names = caps.all’
    (fn th => ASSUME_TAC th >> STRIP_ASSUME_TAC (SELECT_RULE th))
  >- metis_tac [] >>
  asm_simp_tac bool_ss [CL_Model_lfpSel_def] >>
  fs []
QED

(* Lean: ConLeche.Model.lfpSel_eq_of_mem  Model_Inductives_TargetClass.lean:190 *)
Theorem CL_Model_lfpSel_eq_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ex:CL_Name list).
          CL_Model_LfpCover L env (SND mp) ex ==>
          (!(D0:'V CL_Model_LfpDatum) (D:'V CL_Model_LfpDatum).
             MEM D (SND mp) ==>
             (!(n:CL_Name) (n':CL_Name).
                MEM n D.names ==>
                MEM n' D.names ==>
                CL_Model_lfpSel L env mp D0 n' = CL_Model_lfpSel L env mp D0 n))))
Proof
  rpt strip_tac >>
  ‘!x. MEM x D.names ==> CL_Model_lfpNamesOf L env mp x = D.names’ suffices_by
    (strip_tac >> fs [CL_Model_lfpSel_def]) >>
  rpt strip_tac >>
  ‘?mm. mm < D.k /\ CL_Model_LfpDatum_member D mm = x’ by
    metis_tac [CL_Model_lfp_mem_names] >>
  ‘?cv caps. CL_Env_findQ env x = SOME (CL_ConstantInfo_indInfo cv caps)’ by
    metis_tac [CL_Model_LfpCover_member_find] >>
  metis_tac [CL_Model_lfpNamesOf_of_mem, CL_Model_lfp_names_all]
QED

Theorem target_run_outside_lookup:
  CL_TargetMajorRun ops (CL_mkFEnv env) p pfvs fvs mty M /\ M.member = NONE ==>
  M.ind <> CL_quotName /\
  CL_nestContainer (CL_Model_envCtx env) M.ind = SOME (M.nPc, M.ctors) /\
  ?cv caps. CL_Env_findQ env M.ind = SOME (CL_ConstantInfo_indInfo cv caps)
Proof
  strip_tac >> drule_all CL_TargetMajorRun_outside_facts >> strip_tac >>
  ‘CL_FEnv_ok (CL_mkFEnv env)’ by simp [CL_FEnv_ok_mkFEnv] >>
  qpat_x_assum ‘CL_targetOutsideInst_CheckM _ _ _ _ _ = _’ mp_tac >>
  drule CL_Model_targetOutsideInst_find >>
  disch_then (qspecl_then [‘ops’,‘M.ind’,‘M.lvls’,‘M.ds’,‘(M.nIdx,sI)’] assume_tac) >>
  strip_tac >>
  fs [CL_mkFEnv_findQ, CL_Model_targetCtorsOf_mkFEnv]
QED

(* Lean: ConLeche.Model.tgtOutCls_atR  Model_Inductives_TargetClass.lean:207 *)
Theorem CL_Model_tgtOutCls_atR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       (!(mode:CL_CheckMode) (FF:num) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
          CL_TargetMajorRun (CL_fueledOps mode FF) (CL_mkFEnv env) p pfvs fvs mty M ==>
          M.member = NONE ==>
          (!(D:'V CL_Model_LfpDatum). MEM D (SND mp) ==>
             (!(mm:num). mm < D.k ==> CL_Model_LfpDatum_member D mm = M.ind ==>
                (?(cvI:CL_ConstantVal). CL_Model_TgtOutCls L env (SND mp) M D mm cvI)))))
Proof
  rpt strip_tac >> drule_all target_run_outside_lookup >> strip_tac >>
  ‘CL_Model_LfpOwn env D’ by fs [CL_Model_LfpCover_def] >>
  ‘ALL_DISTINCT D.names /\ LENGTH D.names = D.k’ by fs [CL_Model_LfpCover_def] >>
  qpat_x_assum ‘CL_Model_LfpOwn env D’ mp_tac >>
  simp [CL_Model_LfpOwn_def] >> strip_tac >>
  qpat_x_assum ‘!c. c < D.k ==> ?nP' L. _’ (qspec_then ‘mm’ mp_tac) >>
  qpat_x_assum ‘!c. c < D.k ==> ?cv caps. _’ (qspec_then ‘mm’ mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
  qexists_tac ‘cv’ >>
  fs [CL_Model_TgtOutCls_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.tgtOutCls_ofR  Model_Inductives_TargetClass.lean:230 *)
Theorem CL_Model_tgtOutCls_ofR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       (!(mode:CL_CheckMode) (FF:num) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
          CL_TargetMajorRun (CL_fueledOps mode FF) (CL_mkFEnv env) p pfvs fvs mty M ==>
          M.member = NONE ==>
          (?(D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal). CL_Model_TgtOutCls L env (SND mp) M D mm cvI)))
Proof
  rpt strip_tac >> drule_all target_run_outside_lookup >> strip_tac >>
  ‘?D. MEM D (SND mp) /\ MEM M.ind D.names’ by
    metis_tac [CL_Model_lfp_cover_mem, MEM] >>
  ‘?mm. mm < D.k /\ CL_Model_LfpDatum_member D mm = M.ind’ by
    metis_tac [CL_Model_lfp_mem_names] >>
  metis_tac [CL_Model_tgtOutCls_atR]
QED

(* Lean: ConLeche.Model.tgtOutCls_selR  Model_Inductives_TargetClass.lean:247 *)
Theorem CL_Model_tgtOutCls_selR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       (!(mode:CL_CheckMode) (FF:num) (D0:'V CL_Model_LfpDatum) (p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
          CL_TargetMajorRun (CL_fueledOps mode FF) (CL_mkFEnv env) p pfvs fvs mty M ==>
          M.member = NONE ==>
          (?(mm:num) (cvI:CL_ConstantVal). CL_Model_TgtOutCls L env (SND mp) M (CL_Model_lfpSel L env mp D0 M.ind) mm cvI)))
Proof
  rpt strip_tac >> drule_all target_run_outside_lookup >> strip_tac >>
  ‘?D. MEM D (SND mp) /\ MEM M.ind D.names’ by
    metis_tac [CL_Model_lfp_cover_mem, MEM] >>
  ‘MEM (CL_Model_lfpSel L env mp D0 M.ind) (SND mp) /\
   MEM M.ind (CL_Model_lfpSel L env mp D0 M.ind).names’ by
    metis_tac [CL_Model_lfpSel_spec] >>
  ‘?mm. mm < (CL_Model_lfpSel L env mp D0 M.ind).k /\
        CL_Model_LfpDatum_member (CL_Model_lfpSel L env mp D0 M.ind) mm = M.ind’ by
    metis_tac [CL_Model_lfp_mem_names] >>
  metis_tac [CL_Model_tgtOutCls_atR]
QED
