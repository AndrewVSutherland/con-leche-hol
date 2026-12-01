Theory CL3_Verify_Cached_SimCEff_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT_Kernel_CoreDefs CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_3
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isEquivListLM_spec  Verify_Cached_SimCEff.lean:247 *)
Theorem CL_Cached_isEquivListLM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (ls:CL_Level list) (rs:CL_Level list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Triple_CheckCM (CL_Cached_isEquivListLM ls rs) (\(s:CL_Cached_CState). s = s0)
      (\(ob:bool option) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\ ob = CL_Level_isEquivList ls rs)
Proof
  ntac 3 gen_tac >> Induct_on ‘ls’ >> Cases_on ‘rs’ >>
  simp [CL_Triple_CheckCM_run, CL_Cached_isEquivListLM_def,
        CL_Level_isEquivList_def, CL_StateT_pure_apply, CL_StateT_bind_ok] >>
  rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_isEquivLM_spec) >>
  strip_tac >> Cases_on ‘r1’ >> gvs [CL_StateT_pure_apply] >>
  Cases_on ‘x’ >> gvs [CL_StateT_pure_apply] >>
  qpat_x_assum ‘!rs s0. _’ (qspecl_then [‘t’, ‘s1’] mp_tac) >>
  simp [CL_Triple_CheckCM_run] >>
  disch_then (drule_then strip_assume_tac) >> simp []
QED

(* Lean: ConLeche.Cached.instListM_eq  Verify_Cached_SimCEff.lean:287 *)
Theorem CL_Cached_instListM_eq:
  !(e:CL_Expr) (vs:CL_Expr list) (d:num).
    CL_Cached_instListM e vs d =
      (if CL_Expr_bvarB e <= d then CL_StateT_pure e
       else
         CL_StateT_bind CL_StateT_get
           (\(s:CL_Cached_CState).
              case FLOOKUP s.instC (e, (vs, d)) of
                SOME (r:CL_Expr) => CL_StateT_pure r
              | NONE =>
                  CL_StateT_bind
                    (CL_StateT_modifyGet
                       (\(u:CL_Cached_CState).
                          ((),
                           (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := ((if CARD (FDOM s.instC) < CL_Cached_instCCapC then s.instC else FEMPTY) |+ ((e, (vs, d)), CL_Expr_instantiateListC e vs d)) ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))))
                    (\(u0:unit). CL_StateT_pure (CL_Expr_instantiateListC e vs d))))
Proof
  rw [FUN_EQ_THM, CL_Cached_instListM_def, CL_StateT_modifyGet_apply,
      CL_StateT_pure_apply, CL_StateT_bind_apply, CL_StateT_get_apply] >>
  Cases_on ‘FLOOKUP x.instC (e, (vs, d))’ >>
  simp [CL_StateT_bind_apply, CL_StateT_modifyGet_apply, CL_StateT_pure_apply]
QED
