Theory CL3_Verify_Cached_NestPosC_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nestFields_fueled_ok[local]:
  (!prog dep kb e st. CL_FueledM_ok (rec' prog dep kb e st)) ==>
  !nF prog base err j cur st.
    CL_FueledM_ok (CL_nestFields_FueledM rec' prog base err nF j cur st)
Proof
  strip_tac >> Induct >> simp [CL_nestFields_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `cur` >> simp [CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [] >>
  gen_tac >> PairCases_on `a` >> simp [] >>
  irule CL_FueledM_ok_bind >> simp [] >>
  gen_tac >> PairCases_on `a` >> simp [CL_FueledM_ok_pure]
QED

Theorem nestFields_fueled_cons_run[local]:
  (!prog dep kb e st. CL_FueledM_ok (rec' prog dep kb e st)) /\
  CL_Cached_Runs (rec' prog (base + j) 0 a st) (k,nd,st1) /\
  CL_Cached_Runs
    (CL_nestFields_FueledM rec' prog base err nF (j + 1)
       (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) st1)
    (ks,nds,res,st2) ==>
  CL_Cached_Runs (CL_nestFields_FueledM rec' prog base err (SUC nF) j
                    (CL_Expr_forallE a b) st) (k::ks,nd::nds,res,st2)
Proof
  rw [CL_Cached_Runs_def] >>
  rename1 `rec' prog (base + j) 0 a st f = CL_Except_ok (k,nd,st1)` >>
  rename1 `CL_nestFields_FueledM rec' prog base err nF (j + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) st1 g =
           CL_Except_ok (ks,nds,res,st2)` >>
  `CL_FueledM_ok (rec' prog (base + j) 0 a st)` by simp [] >>
  `CL_FueledM_ok (CL_nestFields_FueledM rec' prog base err nF (j + 1)
                (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) st1)` by
    (irule nestFields_fueled_ok >> simp []) >>
  Cases_on `f <= g`
  >- (qexists_tac `g` >>
      `rec' prog (base + j) 0 a st g = CL_Except_ok (k,nd,st1)` by
        metis_tac [CL_FueledM_ok_def] >>
      simp [Once CL_nestFields_FueledM_def, CL_FueledM_bind_def,
            CL_Except_bind_simps, CL_FueledM_pure_def]) >>
  qexists_tac `f` >>
  `CL_nestFields_FueledM rec' prog base err nF (j + 1)
      (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) st1 f =
    CL_Except_ok (ks,nds,res,st2)` by metis_tac [CL_FueledM_ok_def, LESS_EQ_CASES] >>
  simp [Once CL_nestFields_FueledM_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, CL_FueledM_pure_def]
QED

(* Lean: ConLeche.Cached.nestFieldsS_spec  Verify_Cached_NestPosC.lean:305 *)
Theorem CL_Cached_nestFieldsS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_Cached_RecSpec mode env rec rec' ==>
    (!(prog:CL_NestHole list) (base:num) (err:CL_CheckError) (nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode F env s0 ==>
       CL_Expr_WScoped (base + j) cur ==>
       CL_Triple_CheckCM (CL_nestFields_CheckCM rec prog base err nF j cur st)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) (s':CL_Cached_CState).
            CL_Cached_CSOK mode F env s' /\
            CL_Cached_Runs (CL_nestFields_FueledM rec' prog base err nF j cur st) v /\
            CL_Cached_TeleWS (base + j) (FST (SND v)) /\
            CL_Expr_WScoped (base + j + LENGTH (FST (SND v))) (FST (SND (SND v)))))
Proof
  simp [CL_Cached_RecSpec_def, CL_Triple_CheckCM_run] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  ntac 3 gen_tac >> Induct_on `nF`
  >- simp [CL_nestFields_CheckCM_def, CL_nestFields_FueledM_def,
           CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_TeleWS_nil_eq] >>
  rpt gen_tac >> Cases_on `cur` >>
  simp [Once CL_nestFields_CheckCM_def, CL_StateT_throw_apply,
        CL_Cached_wscoped_forallE_eq] >>
  ntac 2 strip_tac >> rpt gen_tac >>
  simp [CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `head` (qx_choose_then `s1` strip_assume_tac)) >>
  PairCases_on `head` >> fs [CL_StateT_bind_ok] >>
  PairCases_on `xx1` >> gvs [CL_StateT_pure_apply] >>
  rename1 `rec prog (base + j) 0 a st s0 = CL_Except_ok ((k,nd,st1),s1)` >>
  rename1 `CL_nestFields_CheckCM rec prog base err nF (j + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) st1 s1 =
           CL_Except_ok ((ks,nds,res,st2),sf)` >>
  `CL_Cached_CSOK mode F env s1 /\
   CL_Cached_Runs (rec' prog (base + j) 0 a st) (k,nd,st1) /\
   CL_Expr_WScoped (base + j) nd` by
    (qpat_x_assum `!prog dep kb e st s0. _`
      (qspecl_then [`prog`, `base + j`, `0`, `a`, `st`, `s0`] mp_tac) >> simp []) >>
  fs [] >>
  `CL_Expr_WScoped (base + (j + 1))
      (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0)` by
    (irule CL_Cached_wscoped_instantiate1_gen >>
     simp [CL_Cached_wscoped_fvar_eq] >>
     `base + j < base + (j + 1)` by decide_tac >>
     metis_tac [CL_Cached_wscoped_succ, ADD_ASSOC]) >>
  qpat_x_assum `!j cur st s0. _`
    (qspecl_then [`j + 1`, `CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0`,
                  `st1`, `s1`] mp_tac) >>
  simp [] >> strip_tac >>
  fs [CL_Cached_TeleWS_cons_eq, GSYM ADD_ASSOC, GSYM ADD1, ADD_CLAUSES] >>
  irule nestFields_fueled_cons_run >> simp [] >>
  qexists_tac `st1` >> simp [GSYM ADD1]
QED
