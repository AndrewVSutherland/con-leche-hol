Theory CL3_Verify_Cached_SimCEff_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Expr CLT_Kernel_Level CLT3_Cached_StateC
  CL_Kernel_Name_1 CL_Kernel_Expr_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.constTy_hit  Verify_Cached_SimCEff.lean:353 *)
Theorem CL_Cached_CSOK_constTy_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (n:CL_Name) (us:CL_Level list) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==>
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.constTyAt (n, us) <> NONE ==>
    FLOOKUP s.constTyAt (n, us) =
      SOME
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
           (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rpt strip_tac >> Cases_on `FLOOKUP s.constTyAt (n, us)` >> gvs [] >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  metis_tac [CL_Cached_RelC_erase, optionTheory.SOME_11]
QED

(* Lean: ConLeche.Cached.CSOK.constTy_insert  Verify_Cached_SimCEff.lean:362 *)
Theorem CL_Cached_CSOK_constTy_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (n:CL_Name) (us:CL_Level list) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==>
    CL_Cached_CSOK mode eager env s ==>
    CL_Cached_CSOK mode eager env
      (<| constTyAt := (s.constTyAt |+ ((n, us), CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us (CL_ConstantInfo_toConstantVal ci).type)) ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)
Proof
  rpt strip_tac >> fs [CL_Cached_CSOK_def] >>
  rpt gen_tac >> simp [FLOOKUP_UPDATE] >>
  IF_CASES_TAC >> gvs [] >> metis_tac [CL_Cached_RelC_refl]
QED

(* Lean: ConLeche.Cached.constTyOf  Verify_Cached_SimCEff.lean:372 *)
Definition CL_Cached_constTyOf_def:
  (CL_Cached_constTyOf : CL_Env -> CL_Name -> CL_Level list -> CL_Expr) (env:CL_Env) (n:CL_Name)
    (us:CL_Level list) =
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) =>
          CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
            (CL_ConstantInfo_toConstantVal ci).type
    | NONE => CL_Expr_bvar 0
End
