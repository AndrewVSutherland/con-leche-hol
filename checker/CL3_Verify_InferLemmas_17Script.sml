Theory CL3_Verify_InferLemmas_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CL_Verify_InferLemmas_2
  CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Kernel_ExprOps CL_Verify_StrLitExpr_1 CLT_Kernel_Level CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1
  CLT3_Kernel_Core CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_IotaReduct_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem rec_rhs_closed[local]:
  CL_EnvWF env /\
  CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  MEM r rules ==> ~CL_Expr_hasFvar r.rhs
Proof
  rw [] >>
  drule CL_Env_findQ_mem >> strip_tac >>
  fs [CL_EnvWF_def] >>
  res_tac >> fs [CL_ConstWF_def]
QED

Theorem find_some_mem[local]:
  !rs r P. FIND P rs = SOME r ==> MEM r rs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> gvs [] >> metis_tac []
QED

Theorem prepareMajor_scoped[local]:
  CL_prepareMajorFueled mode eager env fuel d c isK rules a = CL_Except_ok major ==>
  (!e e'. CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
          CL_Expr_WScoped d e ==> CL_Expr_WScoped d e') ==>
  CL_Expr_WScoped d a ==> CL_Expr_WScoped d major
Proof
  rpt strip_tac >>
  drule_then (qspec_then `CL_Expr_WScoped d` irule) CL_prepareMajorFueled_ind >>
  simp [] >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
  >- (rpt gen_tac >> disch_tac >> drule CL_litMajorToCtorFueled_inv >>
      metis_tac [CL_litToCtorIfNat_WScoped, CL_strLitToConstructor_WScoped])
  >> (rpt gen_tac >> disch_tac >> drule CL_majorToCtor_inv >>
      metis_tac [CL_Expr_WScoped_of_wscopedB])
QED

Theorem iota_scoped[local]:
  CL_iotaRecFueled mode eager env fuel d e = CL_Except_ok (SOME eout) ==>
  CL_EnvWF env ==>
  (!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
         CL_Expr_WScoped d x ==> CL_Expr_WScoped d y) ==>
  CL_Expr_WScoped d e ==> CL_Expr_WScoped d eout
Proof
  disch_tac >> drule CL_iotaRec_inv >> rpt strip_tac >>
  qpat_x_assum `eout = CL_RecRule_iotaReduct _ _ _ _ _` SUBST_ALL_TAC >>
  `!x. MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_WScoped d x`
    by metis_tac [CL_Expr_WScoped_getAppArgs] >>
  `CL_Expr_WScoped d major` by
    (drule_then irule prepareMajor_scoped >> rpt conj_tac >>
     TRY (FIRST_ASSUM ACCEPT_TAC) >>
     qpat_x_assum `!x. MEM x (CL_Expr_getAppArgs e) ==> _` irule >>
     irule CL_getD_mem >> simp []) >>
  irule CL_RecRule_iotaReduct_WScoped >> conj_tac
  >- (rw [MEM_APPEND] >>
      metis_tac [MEM_TAKE, MEM_DROP_IMP, CL_Expr_WScoped_getAppArgs]) >>
  drule find_some_mem >> metis_tac [rec_rhs_closed]
QED

Theorem proj_scoped[local]:
  CL_reduceProjCoreFueled mode eager env fuel d sn i e = CL_Except_ok (SOME m) ==>
  (!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
         CL_Expr_WScoped d x ==> CL_Expr_WScoped d y) ==>
  CL_Expr_WScoped d e ==> CL_Expr_WScoped d m
Proof
  rpt strip_tac >>
  irule (Q.SPECL [`mode`,`eager`,`env`,`fuel`,`d`,`sn`,`i`,`e`,`m`,
                   `CL_Expr_WScoped d`] CL_reduceProjCore_pres) >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  metis_tac [CL_Expr_WScoped_getAppArgs, CL_strLitToConstructor_WScoped]
QED

Theorem nat_reduct_scoped[local]:
  CL_reduceNatFueled mode eager env fuel d e = CL_Except_ok (SOME e2) ==>
  CL_Expr_WScoped d e2
Proof
  disch_tac >> drule CL_reduceNat_inv >> rw [] >> simp [CL_Expr_WScoped_def]
QED

Theorem whnf_loop_scoped[local]:
  CL_EnvWF env ==>
  (!c d e e'. CL_whnfCore mode eager env fuel d e c = CL_Except_ok e' ==>
          CL_Expr_WScoped d e ==> CL_Expr_WScoped d e') ==>
  !n d e e'. CL_whnfLoop_CheckM (CL_pureFns mode eager env fuel) env d n e = CL_Except_ok e' ==>
          CL_Expr_WScoped d e ==> CL_Expr_WScoped d e'
Proof
  ntac 2 disch_tac >> Induct >> simp [Once CL_whnfLoop_CheckM_def] >>
  rpt gen_tac >> disch_tac >> drule CL_whnfStep_inv >> rpt strip_tac >>
  metis_tac [nat_reduct_scoped, CL_unfoldDefinition_WScoped]
QED

(* Lean: ConLeche.whnfPres_WScoped  Verify_InferLemmas.lean:2600 *)
Theorem CL_whnfPres_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num).
       (!(c:bool) (d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnfCore mode eager env fuel d e c = CL_Except_ok e' ==>
          CL_Expr_WScoped d e ==>
          CL_Expr_WScoped d e') /\
       (!(d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnf mode eager env fuel d e = CL_Except_ok e' ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d e'))
Proof
  rpt gen_tac >> disch_tac >> Induct
  >- simp [CL_whnfCore_zero, CL_whnf_zero] >>
  pop_assum strip_assume_tac >> conj_tac
  >- (rpt gen_tac >> Cases_on `e` >>
      TRY (simp [ADD1, CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def] >> NO_TAC) >>
      simp [ADD1]
      >~ [`CL_Expr_letE _ _ _`] >-
        (disch_tac >> drule CL_whnfCore_letE_inv >>
         fs [CL_Expr_WScoped_def] >>
         metis_tac [CL_Expr_WScoped_instantiate1_gen])
      >~ [`CL_Expr_app _ _`] >-
        (disch_tac >> drule CL_whnf_app_inv >>
         rw [CL_Expr_WScoped_def] >>
         TRY (
           qpat_x_assum `CL_whnfCore mode eager env fuel d e'' c = CL_Except_ok e'`
             (fn h => qpat_x_assum `!cc dd x y. CL_whnfCore _ _ _ _ dd x cc = CL_Except_ok y ==> _`
                        (fn ih => ASSUME_TAC ih >> irule (MATCH_MP ih h))) >>
           drule_then irule iota_scoped >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
           rpt strip_tac >> simp [CL_Expr_WScoped_def] >> metis_tac [] >> NO_TAC) >>
         TRY (
           qpat_x_assum `CL_whnfCore _ _ _ _ _ (CL_Expr_instantiate1 _ _ _) _ = _`
             (fn h => qpat_x_assum `!cc dd x y. CL_whnfCore _ _ _ _ dd x cc = CL_Except_ok y ==> _`
                        (fn ih => ASSUME_TAC ih >> irule (MATCH_MP ih h))) >>
           irule CL_Expr_WScoped_instantiate1_gen >> simp [] >>
           qpat_x_assum `CL_whnfCore _ _ _ _ _ _ _ = CL_Except_ok (CL_Expr_lam _ _)`
             (fn h => qpat_x_assum `!cc dd x y. CL_whnfCore _ _ _ _ dd x cc = CL_Except_ok y ==> _`
                        (fn ih => mp_tac (MATCH_MP ih h))) >>
           simp [CL_Expr_WScoped_def] >> metis_tac [] >> NO_TAC) >>
         simp [CL_Expr_WScoped_def] >> metis_tac []) >>
      disch_tac >> drule CL_whnf_proj_inv >>
      rw [CL_Expr_WScoped_def] >> gvs [CL_Expr_WScoped_def] >>
      qpat_x_assum `CL_whnfCore mode eager env fuel d m _ = CL_Except_ok e'`
        (fn h => qpat_x_assum `!cc dd x y. CL_whnfCore _ _ _ _ dd x cc = CL_Except_ok y ==> _`
                   (fn ih => ASSUME_TAC ih >> irule (MATCH_MP ih h))) >>
      drule_then irule proj_scoped >> rpt conj_tac >> rpt strip_tac >> metis_tac []) >>
  simp [ADD1, CL_whnf_succ, CL_whnfBody_CheckM_def] >>
  qpat_x_assum `CL_EnvWF env` (fn wf =>
    qpat_x_assum `!cc dd x y. CL_whnfCore _ _ _ _ dd x cc = CL_Except_ok y ==> _`
      (fn ih => ACCEPT_TAC (SPEC ``CL_whnfLoopFuel``
                            (MATCH_MP (MATCH_MP whnf_loop_scoped wf) ih))))
QED
