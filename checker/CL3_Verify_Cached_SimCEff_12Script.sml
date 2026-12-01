Theory CL3_Verify_Cached_SimCEff_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Expr CLT_Kernel_Level CLT3_Cached_StateC
  CL_Kernel_Name_1 CL_Kernel_Expr_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.constVal_hit  Verify_Cached_SimCEff.lean:390 *)
Theorem CL_Cached_CSOK_constVal_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (n:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
    CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.constValAt (n, us) <> NONE ==>
    FLOOKUP s.constValAt (n, us) = SOME (CL_Expr_instantiateLevelParams cv.levelParams us v)
Proof
  rpt strip_tac >>
  Cases_on `FLOOKUP s.constValAt (n, us)` >> gvs [] >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  qpat_x_assum `!nn uu ii. FLOOKUP s.constValAt (nn, uu) = SOME ii ==> _`
    (qspecl_then [`n`, `us`, `x`] mp_tac) >>
  simp [] >> rpt strip_tac >>
  gvs [CL_ConstantInfo_11, CL_Cached_RelC_def]
QED

(* Lean: ConLeche.Cached.CSOK.constVal_insert  Verify_Cached_SimCEff.lean:399 *)
Theorem CL_Cached_CSOK_constVal_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (n:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
    CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
    CL_Cached_CSOK mode eager env s ==>
    CL_Cached_CSOK mode eager env
      (<| constTyAt := s.constTyAt ; constValAt := (s.constValAt |+ ((n, us), CL_Expr_instantiateLevelParams cv.levelParams us v)) ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  simp [CL_Cached_CSOK_def, FLOOKUP_UPDATE] >> rpt gen_tac >>
  IF_CASES_TAC
  >- (disch_tac >> qexistsl_tac [`cv`, `v`, `hint`] >>
      gvs [CL_Cached_RelC_def]) >>
  strip_tac >>
  qpat_x_assum `!nn uu ii. FLOOKUP s.constValAt (nn, uu) = SOME ii ==> _`
    (qspecl_then [`n'`, `us'`, `i`] irule) >> simp []
QED
