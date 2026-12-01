Theory CL3_Verify_Cached_SimCEff_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Expr CLT_Kernel_Level CLT_Kernel_ExprOps
  CLT3_Cached_StateC CL_Kernel_Name_1 CL_Kernel_Expr_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.ruleBody_hit  Verify_Cached_SimCEff.lean:456 *)
Theorem CL_Cached_CSOK_ruleBody_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (c:CL_Name) (j:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rl:CL_RecRule).
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    FIND (\(r':CL_RecRule). r'.ctor = j) rules = SOME rl ==>
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.ruleBodyAt (c, (j, us)) <> NONE ==>
    FLOOKUP s.ruleBodyAt (c, (j, us)) =
      SOME (CL_Expr_instantiateLevelParams cv.levelParams us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))
Proof
  rpt strip_tac >> Cases_on `FLOOKUP s.ruleBodyAt (c,j,us)` >> gvs [] >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (mp_tac o el 3 o CONJUNCTS o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  disch_then (qspecl_then [`c`, `j`, `us`, `x`] mp_tac) >>
  simp [CL_Cached_RelC_def] >> strip_tac >> gvs []
QED

(* Lean: ConLeche.Cached.CSOK.ruleBody_insert  Verify_Cached_SimCEff.lean:466 *)
Theorem CL_Cached_CSOK_ruleBody_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (c:CL_Name) (j:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rl:CL_RecRule).
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    FIND (\(r':CL_RecRule). r'.ctor = j) rules = SOME rl ==>
    CL_Cached_CSOK mode eager env s ==>
    CL_Cached_CSOK mode eager env
      (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := (s.ruleBodyAt |+ ((c, (j, us)), CL_Expr_instantiateLevelParams cv.levelParams us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))) ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)
Proof
  rw [CL_Cached_CSOK_def, FLOOKUP_UPDATE] >>
  Cases_on `(c,j,us) = (c',j',us')` >> gvs [] >>
  metis_tac [SIMP_CONV (srw_ss ()) [CL_Cached_RelC_def]
               ``!x. CL_Cached_RelC x x`` |> EQT_ELIM]
QED
