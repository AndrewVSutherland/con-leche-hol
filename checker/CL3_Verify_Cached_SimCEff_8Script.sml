Theory CL3_Verify_Cached_SimCEff_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT_Kernel_CoreDefs CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_Kernel_Expr_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.instC_hit  Verify_Cached_SimCEff.lean:306 *)
Theorem CL_Cached_CSOK_instC_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    (!(e:CL_Expr) (vs:CL_Expr list) (d:num).
       FLOOKUP s.instC (e, (vs, d)) <> NONE ==>
       FLOOKUP s.instC (e, (vs, d)) = SOME (CL_Expr_instantiateList e vs d))
Proof
  rw [CL_Cached_CSOK_def] >>
  Cases_on `FLOOKUP s.instC (e, (vs, d))` >> gvs []
QED

(* Lean: ConLeche.Cached.CSOK.instC_insert  Verify_Cached_SimCEff.lean:313 *)
Theorem CL_Cached_CSOK_instC_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    (!(e:CL_Expr) (vs:CL_Expr list) (d:num).
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := ((if CARD (FDOM s.instC) < CL_Cached_instCCapC then s.instC else FEMPTY) |+ ((e, (vs, d)), CL_Expr_instantiateListC e vs d)) ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  rw [CL_Cached_CSOK_def] >>
  Cases_on `CARD (FDOM s.instC) < CL_Cached_instCCapC` >>
  gvs [FLOOKUP_UPDATE, FLOOKUP_EMPTY, CL_Expr_instantiateListC_spec] >>
  Cases_on `e = k` >> Cases_on `vs = vs'` >> Cases_on `d = d'` >> gvs [] >>
  qpat_x_assum `!k vs d r. FLOOKUP s.instC _ = SOME _ ==> _`
    (qspecl_then [`k`, `vs'`, `d'`, `r`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.instantiateList_of_bvarB  Verify_Cached_SimCEff.lean:328 *)
Theorem CL_Cached_instantiateList_of_bvarB:
  !(e:CL_Expr) (d:num). CL_Expr_bvarB e <= d ==> (!(vs:CL_Expr list). CL_Expr_instantiateList e vs d = e)
Proof
  metis_tac [CL_Expr_bvarB_le, CL_Expr_instantiateList_eq_self]
QED
