Theory CL3_Verify_Deep_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT3_Kernel_Env
  CLT_Kernel_Basis_Names CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_EnvWF_1 CLT_Verify_EnvWF
  CLT_Verify_Shift CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Kernel_CoreIO_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_InferIOLeaves_1
  CL3_Verify_InferIOLeaves_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4
  CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10
  CL3_Verify_Deep_11 CL3_Verify_Deep_12 CL3_Verify_Deep_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem io_shift_infer_whnf[local]:
  CL_EnvWF env /\
  CL_WhnfShift mode eager env fuel /\
  p <= d /\ CL_Expr_WScoped d e /\
  (!ty w. CL_inferTypeCoreIO mode eager env fuel d e = CL_Except_ok ty /\
     CL_whnf mode eager env fuel d ty = CL_Except_ok w ==>
     g' (CL_Expr_shiftFrom p w) = CL_Except_map sigma (g w)) ==>
  CL_Except_bind
    (CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCoreIO mode eager env fuel d e))
    (\ty. CL_Except_bind (CL_whnf mode eager env fuel (d + 1) ty) g') =
  CL_Except_map sigma
    (CL_Except_bind (CL_inferTypeCoreIO mode eager env fuel d e)
       (\ty. CL_Except_bind (CL_whnf mode eager env fuel d ty) g))
Proof
  strip_tac >>
  Cases_on ‘CL_inferTypeCoreIO mode eager env fuel d e’ >>
  gvs [CL_Except_map_def, CL_Except_bind_simps] >>
  rename1 ‘CL_inferTypeCoreIO mode eager env fuel d e = CL_Except_ok ty’ >>
  ‘CL_Expr_WScoped d ty’ by metis_tac [CL_inferTypeCoreIO_WScoped] >>
  qpat_x_assum ‘CL_WhnfShift _ _ _ _’ mp_tac >>
  simp [CL_WhnfShift_def] >> disch_then (qspecl_then [‘p’, ‘d’] mp_tac) >>
  simp [] >> disch_then (qspec_then ‘ty’ assume_tac) >>
  gvs [] >>
  Cases_on ‘CL_whnf mode eager env fuel d ty’ >>
  gvs [CL_Except_map_def, CL_Except_bind_simps] >> metis_tac []
QED

Theorem io_shift_open[local]:
  (!p d. p <= d ==> !e. CL_Expr_WScoped d e ==>
     CL_inferTypeCoreIO mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) =
     CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCoreIO mode eager env fuel d e)) /\
  p <= d /\ CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body ==>
  CL_inferTypeCoreIO mode eager env fuel (d + 2)
    (CL_Expr_instantiate1 (CL_Expr_shiftFrom p body)
      (CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p ty)) 0) =
  CL_Except_map (CL_Expr_shiftFrom p)
    (CL_inferTypeCoreIO mode eager env fuel (d + 1)
      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0))
Proof
  strip_tac >>
  ‘p <= d + 1’ by decide_tac >>
  ‘d + 2 = d + 1 + 1’ by decide_tac >> pop_assum SUBST1_TAC >>
  metis_tac [CL_Expr_WScoped_instantiate1, CL_Expr_shiftFrom_instantiate1]
QED

Theorem io_map_simps[local]:
  CL_Except_map f (CL_Except_error err) = CL_Except_error err /\
  CL_Except_map f (CL_Except_ok x) = CL_Except_ok (f x)
Proof
  simp [CL_Except_map_def]
QED

(* Lean: ConLeche.inferIOCore_step  Verify_Deep.lean:1987 *)
Theorem CL_inferIOCore_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_inferTypeCoreIO mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCoreIO mode eager env fuel d e))) ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_inferTypeCoreIO mode eager env (fuel + 1) (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCoreIO mode eager env (fuel + 1) d e)))
Proof
  rpt gen_tac >> disch_tac >>
  ‘CL_ShiftClaims mode eager env fuel ==> CL_WhnfShift mode eager env fuel’
    by simp [CL_ShiftClaims_def] >>
  rpt strip_tac >> res_tac >>
  simp [CL_inferTypeCoreIO_succ] >> Cases_on ‘e’ >>
  fs [CL_Expr_WScoped_def, CL_shiftFrom_fvar, CL_Expr_shiftFrom_def,
      CL_inferBodyIO_CheckM_def, CL_inferIO_def, CL_pureFnsIO_whnf,
      io_map_simps] >-
  (rename1 ‘CL_shiftIdx p i’ >>
   ‘CL_shiftIdx p i < d + 1’ by (rw [CL_shiftIdx_def] >> decide_tac) >>
   simp [CL_shiftTy_def] >> IF_CASES_TAC >> simp [] >>
   irule (GSYM CL_Expr_shiftFrom_eq_self) >>
   ‘i <= p’ by decide_tac >>
   metis_tac [CL_Expr_fvarsBelow_mono, CL_Expr_WScoped_fvarsBelow]) >-
  (rename1 ‘CL_Env_findQ env n’ >> Cases_on ‘CL_Env_findQ env n’ >>
   simp [io_map_simps, CL_Except_bind_simps] >>
   IF_CASES_TAC >> simp [io_map_simps, CL_Except_bind_simps] >>
   irule (GSYM CL_Expr_shiftFrom_eq_self_of_not_hasFvar) >>
   simp [CL_Expr_hasFvar_instantiateLevelParams] >>
   fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac [CL_Env_findQ_mem]) >-
  (irule io_shift_infer_whnf >> simp [] >>
   rpt gen_tac >> strip_tac >> Cases_on ‘w’ >>
   simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, io_map_simps,
         CL_Expr_shiftFrom_instantiate1_gen]) >-
  (irule CL_bind_rel >>
   qexists_tac ‘CL_Expr_shiftFrom p’ >> simp [] >> conj_tac >-
   simp [io_map_simps, CL_Expr_shiftFrom_def, CL_Expr_shiftFrom_abstract1] >>
   irule io_shift_open >> simp []) >-
  (irule io_shift_infer_whnf >> simp [] >>
   rpt gen_tac >> strip_tac >> Cases_on ‘w’ >>
   simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, io_map_simps] >>
   irule CL_bind_rel >>
   qexists_tac ‘CL_Expr_shiftFrom p’ >> simp [] >> conj_tac >-
   (gen_tac >> strip_tac >> rename1 ‘CL_ensureSort_CheckM _ _ _ (CL_Expr_shiftFrom p bt)’ >>
   ‘p <= d + 1’ by decide_tac >>
   ‘CL_Expr_WScoped (d + 1) bt’
     by metis_tac [CL_Expr_WScoped_instantiate1, CL_inferTypeCoreIO_WScoped] >>
   ‘CL_ensureSort_CheckM (CL_pureFnsIO mode eager env fuel) env (d + 2)
      (CL_Expr_shiftFrom p bt) =
     CL_ensureSort_CheckM (CL_pureFnsIO mode eager env fuel) env (d + 1) bt’
     by (‘d + 2 = d + 1 + 1’ by decide_tac >> pop_assum SUBST1_TAC >>
         metis_tac [CL_ensureSort_shift, CL_ensureSortIO_def, CL_ensureSort_def]) >>
   irule CL_bind_rel_eq >> simp [io_map_simps, CL_Expr_shiftFrom_def]) >>
   irule io_shift_open >> simp []) >-
  (simp [GSYM CL_Expr_shiftFrom_instantiate1_gen] >>
   first_x_assum irule >> metis_tac [CL_Expr_WScoped_instantiate1_gen]) >-
  (rename1 ‘CL_inferBodyIO_CheckM _ _ _ (CL_Expr_lit lit)’ >> Cases_on ‘lit’ >>
   simp [CL_inferBodyIO_CheckM_def] >> IF_CASES_TAC >>
   simp [io_map_simps, CL_Expr_shiftFrom_def]) >>
  irule io_shift_infer_whnf >> simp [] >>
  rpt gen_tac >> strip_tac >>
  simp [CL_Expr_getAppFn_shiftFrom, CL_Expr_getAppArgs_shiftFrom] >>
  Cases_on ‘CL_Expr_getAppFn w’ >>
  simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, io_map_simps] >>
  rename1 ‘CL_Env_findProjQ env name i’ >>
  Cases_on ‘CL_Env_findProjQ env name i’ >> simp [io_map_simps] >>
  IF_CASES_TAC >> simp [io_map_simps] >>
  irule CL_bind_rel_eq >> simp [io_map_simps] >>
  metis_tac [CL_ProjEntry_typeAt_shiftFrom]
QED
