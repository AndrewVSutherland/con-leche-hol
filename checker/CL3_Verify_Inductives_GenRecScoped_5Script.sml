Theory CL3_Verify_Inductives_GenRecScoped_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT_Verify_Inductives_NestedRead CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Verify_InstLevels_1 CLT_Kernel_Level CLT3_Kernel_CheckerBase
  CLT_Prelude CLT3_Prelude CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
  CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Kernel_CheckerBase_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Verify_Inductives_GenRecScoped_1 CL3_Verify_Inductives_GenRecScoped_2
  CL3_Verify_Inductives_GenRecScoped_3 CL3_Verify_Inductives_GenRecScoped_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem gen_scoped_head_mem[local]:
  CL_List_headQ xs = SOME x ==> MEM x xs
Proof
  Cases_on `xs` >> simp [CL_List_headQ_def] >> metis_tac []
QED

Theorem gen_scoped_former[local]:
  !mode FF env p M ty.
    CL_EnvWF env ==>
    (!cv. MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    LENGTH (CL_BlockShape_memberNames p) <= LENGTH (CL_BlockShape_formers p) ==>
    (!t. M.member = SOME t ==> t < LENGTH (CL_BlockShape_memberNames p)) ==>
    CL_classFormerTy_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env)
      (CL_BlockShape_formers p) M = CL_Except_ok ty ==>
    CL_ScB 0 ty
Proof
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `M.member` >> fs [CL_classFormerTy_CheckM_def]
  >- (fs [CL_mkFEnv_findQ_fun, CL_mkFEnv_env] >>
      Cases_on `CL_Env_findQ env M.ind` >> gvs [] >>
      Cases_on `x` >> gvs [CL_Except_bind_ok] >>
      rename1 `CL_Env_findQ env M.ind = SOME (CL_ConstantInfo_indInfo cv caps)` >>
      drule CL_Env_findQ_mem >> strip_tac >>
      `CL_ConstWF env (CL_ConstantInfo_indInfo cv caps)` by
        (qpat_assum `CL_EnvWF env` (irule o CONJUNCT1 o REWRITE_RULE [CL_EnvWF_def]) >>
         simp []) >>
      fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def] >>
      irule CL_ScB_of_closed >>
      simp [CL_Expr_hasFvar_instantiateLevelParams,
            CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
      conj_tac
      >- (`!d e w. (CL_fueledOps mode FF).whnf env d e = CL_Except_ok w ==>
                    CL_Expr_WScoped d e ==> CL_Expr_WScoped d w` by
            (qpat_assum `CL_EnvWF env` (mp_tac o Q.SPEC `FF` o
               MATCH_MP (Q.SPECL [`mode`, `F`, `env`] CL_whnf_WScoped)) >>
             simp [CL_fueledOps_def]) >>
          drule CL_familyTelescope_hasFvar >>
          disch_then (drule_then irule) >> simp [])
      >- (`!d e w. (CL_fueledOps mode FF).whnf env d e = CL_Except_ok w ==>
                    CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w` by
            (qpat_assum `CL_EnvWF env` (mp_tac o Q.SPEC `FF` o
               MATCH_MP (Q.SPECL [`mode`, `F`, `env`] CL_whnf_looseBVars)) >>
             simp [CL_fueledOps_def]) >>
          drule CL_familyTelescope_bounded >>
          disch_then (drule_then irule) >> simp []))
  >- (`x < LENGTH (CL_BlockShape_formers p)` by metis_tac [LESS_LESS_EQ_TRANS] >>
      gvs [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM])
QED

Theorem gen_scoped_prefix_ignore_pre[local]:
  CL_ClassGen_prefixBinders (CL_genRecGen p params Ms formerTys rd ctors pre) =
  CL_ClassGen_prefixBinders (CL_genRecGen p params Ms formerTys rd ctors [])
Proof
  simp [EXT (Q.GEN `x` (SPEC_ALL CL_ClassGen_binder_def)),
        CL_ClassGen_prefixBinders_def, CL_ClassGen_motiveTy_def,
        CL_ClassGen_minorTy_def, CL_ClassGen_major_def, CL_ClassGen_ihParts_def,
        CL_ClassGen_motVar_def, CL_ClassGen_slotVar_def, CL_genRecGen_def]
QED

fun consume 0 th = strip_assume_tac th
  | consume n th = drule_then (consume (n - 1)) th;

(* Lean: ConLeche.genScoped_of_run  Verify_Inductives_GenRecScoped.lean:632 *)
Theorem CL_genScoped_of_run:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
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
    CL_EnvWF env1 ==>
    CL_EnvWF envC ==>
    (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    LENGTH (CL_BlockShape_memberNames p) <= LENGTH (CL_BlockShape_formers p) ==>
    (!(ctorList:(CL_ConstantVal # num) list). MEM ctorList (CL_BlockShape_memberCtors p) ==> (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_ScB 0 (FST c).type)) ==>
    CL_NfStScoped p.nP pos ==>
    CL_ClassGenScoped (CL_GenRecRun_g mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out R)
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_all CL_genRun_params >> strip_tac >>
  drule_then (consume 6) CL_genRun_tbl_scoped >>
  drule_then (consume 3) CL_genRun_cls >>
  drule CL_genRun_ctor >> strip_tac >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  simp [CL_ClassGenScoped_def, CL_GenRecRun_g_def] >>
  simp [Once gen_scoped_prefix_ignore_pre] >>
  simp [CL_genRecGen_def] >>
  rpt conj_tac
  >- (rpt gen_tac >> simp [CL_List_getD_def] >>
      Cases_on `oEL c (FST (SND (SND (SND (SND (SND (SND (SND R))))))))` >> simp [CL_Option_getD_def, CL_instInhabitedTargetMajor_def] >>
      metis_tac [])
  >- (rpt strip_tac >>
      drule CL_except_mapM_getElemQ >> strip_tac >>
      qpat_x_assum `!i a. oEL i _ = SOME a ==> ?b. _`
        (qspecl_then [`c`, `EL c (FST (SND (SND (SND (SND (SND (SND (SND R))))))))`] mp_tac) >>
      simp [Once oEL_THM] >> strip_tac >>
      simp [CL_List_getD_def, CL_Option_getD_def] >>
      irule gen_scoped_former >>
      metis_tac [oEL_EQ_EL])
  >- (rpt strip_tac >>
      qpat_x_assum `!c x. MEM x _ ==> ?M ctor. _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_ClassCtorRun_def]) >>
      qpat_x_assum `x = (_:CL_ClassCtor)`
        (assume_tac o SIMP_RULE (srw_ss()) [] o AP_TERM ``\x:CL_ClassCtor. x.tyN``) >>
      fs [CL_List_getD_def, CL_Option_getD_def] >>
      drule gen_scoped_head_mem >> simp [MEM_FILTER] >> strip_tac >>
      metis_tac [])
  >- (rpt strip_tac >>
      qpat_x_assum `!c x. MEM x _ ==> ?M ctor. _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_ClassCtorRun_def]) >>
      fs [CL_List_getD_def, CL_Option_getD_def] >>
      qpat_assum `!c M. oEL c _ = SOME M ==> _`
        (drule_then strip_assume_tac) >>
      qpat_assum `!k. MEM k _.ctors ==> CL_ScB 0 (CL_targetCtorAt _ (FST k))`
        (drule_then assume_tac) >>
      drule CL_ScB_of_instPisWith >> disch_then irule >>
      simp [] >> irule (Q.SPEC `0` CL_ScB_mono) >> simp [])
  >- (rpt gen_tac >> strip_tac >> drule CL_classRead_order >>
      disch_then (drule_then (fn th =>
        assume_tac (CONJUNCT2 th) >> conj_tac >- ACCEPT_TAC (CONJUNCT1 th))) >>
      rpt strip_tac >>
      qpat_x_assum `!c x. MEM x _ ==> ?M ctor. _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_ClassCtorRun_def]) >>
      qpat_x_assum `x = (_:CL_ClassCtor)`
        (assume_tac o SIMP_RULE (srw_ss()) [] o AP_TERM ``\x:CL_ClassCtor. x.cv``) >>
      gvs [] >>
      drule CL_classMinorSlot_unique >> disch_then (drule_then strip_assume_tac) >>
      gvs [] >>
      drule CL_classFieldsOf_rec >> disch_then (drule_then strip_assume_tac) >>
      qpat_assum `!q. MEM q _ ==> ?a. _`
        (drule_then (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])))
QED
