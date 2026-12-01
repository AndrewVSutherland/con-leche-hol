Theory CL3_Verify_Cached_TargetRecC_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Verify_EnvWF CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps
  CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Level CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_Cached_TargetRecC_1
  CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4
  CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem cached_oEL_mem[local]:
  oEL i xs = SOME x ==> MEM x xs
Proof
  simp [oEL_EQ_EL] >> metis_tac [EL_MEM]
QED

(* Lean: ConLeche.Cached.envWF_consBlockRecsT  Verify_Cached_TargetRecC.lean:327 *)
Theorem CL_Cached_envWF_consBlockRecsT:
  !(q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       MEM t out ==>
       ~CL_Expr_hasFvar (FST t).type /\
       CL_Expr_allLevelParamsDefined (FST t).levelParams (FST t).type /\
       CL_Expr_constsResolve env (FST t).type /\
       CL_Expr_looseBVarsBounded 0 (FST t).type /\
       (!(rhs:CL_Expr).
          MEM rhs (SND (SND t)) ==>
          ~CL_Expr_hasFvar rhs /\
          CL_Expr_allLevelParamsDefined (FST t).levelParams rhs /\
          CL_Expr_constsResolve
            (CL_consBlockRecsBare q 0
               (MAP (\(t1:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t1, (FST (SND t1)).nIdx))
                  out)
               env)
            rhs /\
          CL_Expr_looseBVarsBounded 0 rhs)) ==>
    (!(i:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i out = SOME t ==>
       (FST (SND t)).member = NONE ==>
       CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST t).levelParams (FST t).type
         (CL_BlockShape_majorIdxAt q i)
         (CL_BlockShape_rulePrefixAt q i)
         (FST (SND t)).nPc
         (FST (SND t)).lvls
         (MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt q i) 0) (FST (SND t)).ds)) ==>
    (!(i:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i out = SOME t ==>
       (!(j:num) (rhs:CL_Expr) (ctor:CL_ConstantVal # num).
          oEL j (SND (SND t)) = SOME rhs ==>
          oEL j (FST (SND t)).ctors = SOME ctor ==>
          CL_BlockShape_rulePrefixAt q i <= CL_BlockShape_majorIdxAt q i /\
          IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt q i + SND ctor) rhs))) ==>
    (!(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM t out ==> CL_LitShapeAt (FST t)) ==>
    CL_EnvWF (CL_consBlockRecsT q 0 out env)
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!n. IS_SOME (CL_Env_findQ env n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsT q 0 out env) n)`
    by metis_tac [CL_Cached_findQ_consBlockRecsT_le] >>
  `!n. IS_SOME (CL_Env_findQ
       (CL_consBlockRecsBare q 0 (MAP (\t. (FST t, (FST (SND t)).nIdx)) out) env) n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsT q 0 out env) n)`
    by (qspecl_then [`q`, `0`, `out`, `env`, `env`] mp_tac
          CL_Cached_findQ_consBlockRecsT_of_bare >> simp []) >>
  fs [CL_EnvWF_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (
    drule CL_Cached_mem_consBlockRecsT >> strip_tac
    >- metis_tac [CL_ConstWF_mono] >>
    gvs [] >>
    drule cached_oEL_mem >> strip_tac >>
    qpat_x_assum `!t. MEM t out ==> ~CL_Expr_hasFvar _ /\ _`
      (drule_then strip_assume_tac) >>
    irule CL_structConstWF >> simp [CL_ConstantInfo_toConstantVal_def] >>
    REVERSE conj_tac >- metis_tac [CL_Expr_constsResolve_of_find] >>
    rpt gen_tac >> strip_tac >>
    fs [CL_generatedRules_def] >>
    Cases_on `(FST (SND t)).member` >> fs []
    >- (
      fs [MEM_MAP] >> gvs [CL_auxRuleFire_def] >>
      drule CL_sumRules_mem >> strip_tac >>
      qpat_x_assum `!rhs. MEM rhs (SND (SND t)) ==> _`
        (drule_then strip_assume_tac) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qspecl_then
            [`CL_consBlockRecsBare q 0 (MAP (\t. (FST t, (FST (SND t)).nIdx)) out) env`,
             `CL_consBlockRecsT q 0 out env`] mp_tac CL_Expr_constsResolve_of_find >>
          simp []) >>
      qpat_x_assum `!i t. oEL i out = SOME t ==> _ ==> CL_NestedRead _ _ _ _ _ _ _ _`
        (qspecl_then [`i`, `t`] mp_tac) >>
      simp [] >> rw [CL_NestedRead_def] >> metis_tac [CL_Expr_constsResolve_of_find]) >>
    drule CL_sumRules_mem >> strip_tac >>
    qpat_x_assum `!rhs. MEM rhs (SND (SND t)) ==> _`
      (drule_then strip_assume_tac) >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qspecl_then
          [`CL_consBlockRecsBare q 0 (MAP (\t. (FST t, (FST (SND t)).nIdx)) out) env`,
           `CL_consBlockRecsT q 0 out env`] mp_tac CL_Expr_constsResolve_of_find >>
        simp []) >>
    simp [])
  >- (drule CL_Cached_mem_consBlockRecsT >> strip_tac >> gvs [] >>
      metis_tac [cached_oEL_mem, CL_LitShapeAt_def, CL_ConstantInfo_toConstantVal_def])
  >- (fs [CL_Cached_consBlockRecsT_tables] >> metis_tac [CL_TableWF_mono])
  >- (drule CL_Cached_mem_consBlockRecsT >> strip_tac >> gvs [] >>
      irule CL_IndWF_of_not_ind >> simp [])
  >- (drule CL_Cached_mem_consBlockRecsT >> strip_tac >> gvs [] >>
      irule CL_CtorWF_of_not_ctor >> simp [])
  >- (drule CL_Cached_mem_consBlockRecsT >> strip_tac >> gvs [] >>
      simp [CL_RuleWF_def] >> rpt strip_tac >>
      drule CL_Cached_generatedRules_getElem >> strip_tac >> metis_tac [])
QED
