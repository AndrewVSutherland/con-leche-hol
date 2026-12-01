Theory CL3_Model_Inductives_GenRecRules_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Denote
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_ClassGenStep_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genIhdAV_length  Model_Inductives_GenRecRules.lean:489 *)
Theorem CL_Model_genIhdAV_length:
  !(env:CL_Env) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (g:CL_ClassGen) (rd:CL_ClassRead) (phi:CL_Name -> num) (c:num) (j:num).
    LENGTH (CL_Model_genIhdR acval env out g rd phi c j) =
      LENGTH (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j))
Proof
  simp [CL_Model_genIhdR_def, LET_THM, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.genRowB  Model_Inductives_GenRecRules.lean:494 *)
Theorem CL_Model_genRowB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (fe:CL_FEnv).
          CL_FEnv_ok fe ==>
          (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L env m ==>
             (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
                CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R))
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
                CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R) ==>
                (!(psi:CL_Name -> num) (c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                   oEL c (CL_tgtRs out) = SOME r ==>
                   (!(j:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                      oEL j (SND (SND (SND r))) = SOME ctor ==>
                      oEL j (FST (SND r)) = SOME rhs ==>
                      CL_Semantics_DomsBelow (CL_BlockShape_rulePrefixAt p c)
                        (CL_Model_tgtFdomsAV p out m env psi c j) /\
                      (!(e:CL_Term_Term).
                         MEM e (CL_Model_tgtEsAV p out m env psi c j) ==>
                         CL_Term_Term_bvarsBelow
                           (CL_BlockShape_rulePrefixAt p c +
                              LENGTH (CL_Model_tgtFdomsAV p out m env psi c j))
                           e) /\
                      CL_Term_Term_bvarsBelow
                        (CL_BlockShape_rulePrefixAt p c + LENGTH (CL_Model_tgtFdomsAV p out m env psi c j))
                        (CL_Model_tgtMkAV p out m env psi c j) /\
                      (!(v:CL_Term_Term).
                         MEM v
                           (CL_Model_genIhsR m env (LENGTH (CL_tgtRs out)) out
                              (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                              (FST (SND R))
                              psi
                              c
                              j) ==>
                         CL_Term_Term_bvarsBelow
                           (LENGTH (CL_tgtRs out) + CL_BlockShape_rulePrefixAt p c +
                              LENGTH (CL_Model_tgtFdomsAV p out m env psi c j))
                           v) /\
                      CL_Term_Term_bvarsBelow
                        (CL_BlockShape_rulePrefixAt p c + LENGTH (CL_Model_tgtFdomsAV p out m env psi c j) +
                           LENGTH
                             (CL_Model_genIhsR m env (LENGTH (CL_tgtRs out)) out
                                (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                                (FST (SND R))
                                psi
                                c
                                j))
                        (CL_Model_genRbAV (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                           (FST (SND R))
                           c
                           j)))))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> drule_all CL_Model_genFrameAt >> strip_tac
  >> qabbrev_tac `gg = CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R`
  >> `CL_ClassGen_prefixBinders gg = SOME gg.pre` by fs [CL_ClassGenScoped_def]
  >> `LENGTH gg.pre = gg.nP + LENGTH gg.slots`
       by (drule_all CL_ClassGen_prefixBinders_scoped >> simp [])
  >> `0 < LENGTH gg.pre` by decide_tac
  >> qpat_x_assum `LENGTH gg.pre = _` kall_tac
  >> drule_all CL_ScB_openPis >> strip_tac
  >> `LENGTH (CL_Model_tgtFdomsAV p out m env psi c j) = SND ctor`
       by simp [CL_Model_tgtFdomsAV_def, CL_Model_readOpenedDoms_length_eq]
  >> `0 < LENGTH (CL_tgtRs out)` by
       (qpat_x_assum `oEL c (CL_tgtRs out) = SOME r` mp_tac
        >> simp [oEL_EQ_EL] >> decide_tac)
  >> asm_rewrite_tac [] >> rpt conj_tac
  >- (simp [CL_Model_tgtFdomsAV_def]
      >> drule_then (drule_then irule) CL_Model_readOpenedDoms_below'
      >> simp [])
  >- (simp [CL_Model_tgtEsAV_def, MEM_MAP] >> rpt strip_tac
      >> qpat_x_assum `e = _` SUBST1_TAC
      >> drule_then (drule_then irule) CL_Model_readD_below'
      >> conj_tac >- decide_tac
      >> disj1_tac >> irule CL_ScB_getAppArgs >> qexists_tac `res`
      >> asm_rewrite_tac [] >> drule MEM_DROP_IMP >> simp [])
  >- (simp [CL_Model_tgtMkAV_def]
      >> drule_then (drule_then irule) CL_Model_readD_below'
      >> conj_tac >- decide_tac
      >> disj1_tac >> irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_APPEND]
      >> rpt strip_tac
      >- (irule CL_ScB_mono >> qexists_tac `LENGTH gg.pre`
          >> simp [])
      >> qpat_x_assum `MEM _ fvs` mp_tac
      >> pure_rewrite_tac [MEM_EL] >> strip_tac
      >> `oEL n fvs = SOME (EL n fvs)` by fs [oEL_EQ_EL]
      >> qpat_x_assum `!k x. oEL k fvs = SOME x ==> _`
           (drule_then strip_assume_tac)
      >> asm_rewrite_tac [] >> irule CL_ScB_fvar >> fs [])
  >- (simp [CL_Model_genIhsR_def, MEM_MAP, GSYM ADD_ASSOC] >> rpt strip_tac
      >> qpat_x_assum `v = _` SUBST1_TAC
      >> `CL_ScB 0 (CL_Model_tgtRhsOf out c j)` by simp []
      >> `0 < LENGTH gg.pre + (CL_Model_genCtorAt gg (FST (SND R)) c j).nF`
           by (simp [] >> decide_tac)
      >> drule_then (drule_then (drule_all_then mp_tac)) CL_Model_genIhdAV_below
      >> simp [] >> strip_tac
      >> ONCE_REWRITE_TAC [numLib.DECIDE ``!a b c:num. a + (b + c) = b + (a + c)``]
      >> irule CL_Model_genIhAV_below >> simp [] >> gvs [GSYM ADD_ASSOC])
  >- (asm_rewrite_tac [CL_Model_genIhsR_def, LENGTH_MAP, CL_Model_genIhdAV_length, CL_Model_genRbAV_def]
      >> irule CL_Model_genRb0_below >> simp [])
QED
