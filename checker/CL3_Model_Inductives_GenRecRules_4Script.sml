Theory CL3_Model_Inductives_GenRecRules_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_TargetRuleData_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genIhdAV_oEL_mem[local]:
  !k xs x. oEL k xs = SOME x ==> MEM x xs
Proof
  Induct >> Cases_on `xs` >> simp [oEL_def]
QED

Theorem genIhdAV_dropLast_mem[local]:
  !xs x. MEM x (CL_List_dropLast xs) ==> MEM x xs
Proof
  Induct >> simp [CL_List_dropLast_def] >>
  Cases_on `xs` >> gvs [CL_List_dropLast_def] >> metis_tac []
QED

Theorem genIhdAV_arg_scoped[local]:
  !out D c j k.
    CL_ScB 0 (CL_Model_tgtRhsOf out c j) ==>
    let a = CL_List_getD (CL_Model_genRuleArgs out D c j) k CL_instInhabitedExpr in
    CL_ScB D a \/ a = CL_instInhabitedExpr
Proof
  rpt strip_tac >> simp [CL_Model_genRuleArgs_def] >>
  Cases_on `CL_Model_openLamsM D (CL_Model_tgtRhsOf out c j) 0`
  >- simp [CL_Option_getD_def, CL_instInhabitedExpr_def, CL_Expr_getAppArgs_def,
           CL_List_getD_def, oEL_THM] >>
  PairCases_on `x` >> simp [CL_Option_getD_def, CL_List_getD_def] >>
  qpat_x_assum `CL_Model_openLamsM _ _ _ = _`
    (mp_tac o MATCH_MP CL_Model_openLamsM_scoped) >>
  simp [] >> strip_tac >>
  Cases_on `oEL k (CL_Expr_getAppArgs x1)` >> simp [] >>
  metis_tac [CL_ScB_getAppArgs, genIhdAV_oEL_mem]
QED

Theorem genIhdAV_open_scoped[local]:
  !tele a D.
    CL_ScB D a \/ a = CL_instInhabitedExpr ==>
    ?bs call.
      CL_Option_getD (CL_Model_openLamsM tele a D) ([], CL_instInhabitedExpr) = (bs, call) /\
      (!k b. oEL k bs = SOME b ==> CL_ScB (D + k) b) /\
      (CL_ScB (D + LENGTH bs) call \/ call = CL_instInhabitedExpr)
Proof
  rpt gen_tac >> strip_tac
  >- (Cases_on `CL_Model_openLamsM tele a D`
      >- simp [CL_Option_getD_def, oEL_THM] >>
      PairCases_on `x` >> simp [CL_Option_getD_def] >>
      qpat_x_assum `CL_Model_openLamsM _ _ _ = _`
        (fn th => mp_tac (MATCH_MP CL_Model_openLamsM_scoped th) >>
                  mp_tac (MATCH_MP CL_Model_openLamsM_length th)) >>
      simp [] >> strip_tac >> simp []) >>
  gvs [] >> Cases_on `tele` >>
  simp [CL_instInhabitedExpr_def, CL_Model_openLamsM_def, CL_Option_getD_def, oEL_THM]
QED

Theorem genIhdAV_last_scoped[local]:
  !xs D.
    (!b. MEM b xs ==> CL_ScB D b) ==>
    CL_ScB D (CL_Model_GenRuleSyn_getLastD xs CL_instInhabitedExpr) \/
    CL_Model_GenRuleSyn_getLastD xs CL_instInhabitedExpr = CL_instInhabitedExpr
Proof
  rpt strip_tac >> Cases_on `xs = []` >>
  simp [CL_Model_GenRuleSyn_getLastD_def] >> metis_tac [MEM_LAST_NOT_NIL]
QED


(* Lean: ConLeche.Model.genIhdAV_below  Model_Inductives_GenRecRules.lean:292 *)
Theorem CL_Model_genIhdAV_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (g:CL_ClassGen) (rd:CL_ClassRead) (phi:CL_Name -> num) (c:num) (j:num).
          CL_ScB 0 (CL_Model_tgtRhsOf out c j) ==>
          0 < LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF ==>
          (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
             MEM q (CL_Model_genIhdR m env out g rd phi c j) ==>
             CL_Semantics_DomsBelow (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) (FST (SND q)) /\
             (!(e:CL_Term_Term).
                MEM e (FST (SND (SND q)) ++ [SND (SND (SND q))]) ==>
                CL_Term_Term_bvarsBelow
                  (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF + LENGTH (FST (SND q)))
                  e))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  pop_assum
    (qx_choose_then `l` strip_assume_tac o
     SIMP_RULE pure_ss [CL_Model_genIhdR_def, LET_THM, MEM_MAP]) >>
  gvs [CL_Model_readLamBs_length] >>
  qabbrev_tac `D = LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF` >>
  qabbrev_tac `a = CL_List_getD (CL_Model_genRuleArgs out D c j)
                   (l + (CL_Model_genCtorAt g rd c j).nF) CL_instInhabitedExpr` >>
  mp_tac (Q.SPECL [`SND (SND (CL_List_getD (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)) l (0,(0,0))))`, `a`, `D`] genIhdAV_open_scoped) >>
  impl_tac
  >- (unabbrev_all_tac >> irule (SIMP_RULE pure_ss [LET_THM] genIhdAV_arg_scoped) >> simp []) >>
  disch_then (qx_choose_then `bs` (qx_choose_then `call`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
  simp [CL_Model_readLamBs_length] >>
  `!x. MEM x (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) ==>
       CL_ScB (D + LENGTH bs) x` by
    (rpt strip_tac >> Cases_on `call = CL_instInhabitedExpr` >>
     gvs [CL_instInhabitedExpr_def, CL_Expr_getAppArgs_def] >>
     metis_tac [MEM_DROP_IMP, CL_ScB_getAppArgs]) >>
  `0 < D + LENGTH bs` by decide_tac >>
  conj_tac
  >- (irule (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_Model_readLamBs_below) >> simp [] >> qexists_tac `L` >> simp []) >>
  qpat_x_assum `CL_ScB _ call \/ _` kall_tac >>
  simp [MEM_APPEND, MEM_MAP, CL_Model_readLamBs_length] >>
  rpt strip_tac >> gvs [] >>
  irule (Q.SPEC `(L:'V CL_SetTheory_ops)` CL_Model_readD_below') >> simp [] >>
  metis_tac [genIhdAV_dropLast_mem, genIhdAV_last_scoped]
QED
