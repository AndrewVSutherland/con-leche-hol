Theory CL3_Semantics_DeclWF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Basis_Quot CL3_Verify_InstLevels_1 CL_EvalLemmas
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Verify_EnvWF
  CLT_Kernel_Level CLT3_Kernel_Basis CLT_Kernel_Basis_Names CL_Verify_EnvWF_1 CLT_Kernel_Basis
  CL_Verify_IotaReduct_1 CL_Verify_InstLevels_1 CLT_Kernel_Basis_Builder CLT3_Kernel_CoreDefs
  CLT_Kernel_Basis_Quot CLT_Kernel_PropWhen CLT3_Kernel_Canon CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names
  CLT3_Kernel_StdAxioms CLT3_Kernel_Inductives_BlockShape CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Semantics_DeclRun_1 CL3_Kernel_TypeChecker_1 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Semantics_Decl_1 CL3_Kernel_StdAxioms_1 CL3_Kernel_CoreDefs_1
  CL3_Kernel_TrustAxioms_1 CL3_Semantics_Bridge_Sound_1 CL3_Semantics_Inductives_DeclBlockWF_1
  CL3_Semantics_Inductives_DeclBlock_1 CL3_Semantics_Inductives_DeclBlock_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.ConstantValRun.envWF_cons  Semantics_DeclWF.lean:37 *)
Theorem CL_Semantics_ConstantValRun_envWF_cons:
  !(FF:num) (env:CL_Env) (cv:CL_ConstantVal) (type':CL_Expr).
    CL_EnvWF env ==>
    CL_Semantics_ConstantValRun FF env cv type' ==>
    (!(c:CL_ConstantInfo).
       CL_ConstantInfo_toConstantVal c =
         (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ==>
       (!(cv':CL_ConstantVal) (v:CL_Expr) (h:CL_ReducibilityHint). c <> CL_ConstantInfo_defnInfo cv' v h) ==>
       (!(cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          c <> CL_ConstantInfo_recInfo cv' mI rP isK rules) ==>
       (!(cv':CL_ConstantVal) (caps:CL_IndCaps). c <> CL_ConstantInfo_indInfo cv' caps) ==>
       (!(cv':CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name). c <> CL_ConstantInfo_ctorInfo cv' nP nF TT) ==>
       CL_EnvWF <| consts := (c :: env.consts) ; tables := env.tables |>)
Proof
  rpt strip_tac >>
  qspec_then `cv` strip_assume_tac CL_ConstantVal_literal_nchotomy >>
  irule CL_EnvWF_cons >>
  gvs [CL_Semantics_ConstantValRun_def, CL_LitShapeAt_def,
       CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def] >>
  metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.Semantics.ConstantValRun.envWF_axiom  Semantics_DeclWF.lean:57 *)
Theorem CL_Semantics_ConstantValRun_envWF_axiom:
  !(FF:num) (env:CL_Env) (cv:CL_ConstantVal) (type':CL_Expr).
    CL_EnvWF env ==>
    CL_Semantics_ConstantValRun FF env cv type' ==>
    CL_EnvWF
      <| consts := (CL_ConstantInfo_axiomInfo
                    (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                    env.consts) ;
         tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_Semantics_ConstantValRun_envWF_cons >>
  simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.ConstantValRun.envWF_thm  Semantics_DeclWF.lean:64 *)
Theorem CL_Semantics_ConstantValRun_envWF_thm:
  !(FF:num) (env:CL_Env) (cv:CL_ConstantVal) (type':CL_Expr).
    CL_EnvWF env ==>
    CL_Semantics_ConstantValRun FF env cv type' ==>
    CL_EnvWF
      <| consts := (CL_ConstantInfo_thmInfo
                    (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                    env.consts) ;
         tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_Semantics_ConstantValRun_envWF_cons >>
  simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.ConstantValRun.envWF_defn  Semantics_DeclWF.lean:71 *)
Theorem CL_Semantics_ConstantValRun_envWF_defn:
  !(FF:num) (env:CL_Env) (cv:CL_ConstantVal) (value:CL_Expr) (type':CL_Expr) (value':CL_Expr) (hint:CL_ReducibilityHint).
    CL_EnvWF env ==>
    CL_Semantics_ConstantValRun FF env cv type' ==>
    CL_Semantics_ValueFrontRun FF env cv value type' value' ==>
    CL_EnvWF
      <| consts := (CL_ConstantInfo_defnInfo
                    (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal)
                    value'
                    hint ::
                    env.consts) ;
         tables := env.tables |>
Proof
  rpt strip_tac >> qspec_then `cv` strip_assume_tac CL_ConstantVal_literal_nchotomy >> irule CL_EnvWF_cons >>
  gvs [CL_Semantics_ConstantValRun_def, CL_Semantics_ValueFrontRun_def, CL_LitShapeAt_def,
       CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def,
       CL_ConstantInfo_toConstantVal_def] >>
  rpt conj_tac >> TRY (irule CL_Expr_constsResolve_mono >> simp [] >> NO_TAC) >>
  first_x_assum irule >> simp [CL_ConstantVal_component_equality, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Semantics.quotNeeds  Semantics_DeclWF.lean:94 *)
Definition CL_Semantics_quotNeeds_def:
  (CL_Semantics_quotNeeds : CL_QuotKind -> CL_Name list) (k:CL_QuotKind) =
    CL_ConstantInfo_name (CL_quotPin k) ::
      (case k of
         CL_QuotKind_type => [CL_eqName]
       | CL_QuotKind_ctor => [CL_quotName]
       | CL_QuotKind_lift => [CL_eqName; CL_quotName; CL_quotMkName]
       | CL_QuotKind_sound => [CL_eqName; CL_quotName; CL_quotMkName]
       | CL_QuotKind_ind => [CL_quotName; CL_quotMkName])
End

(* Lean: ConLeche.Semantics.quotStub  Semantics_DeclWF.lean:102 *)
Definition CL_Semantics_quotStub_def:
  (CL_Semantics_quotStub : CL_QuotKind -> CL_Env) (k:CL_QuotKind) =
    <| consts := MAP
                 (\(n:CL_Name).
                    CL_ConstantInfo_axiomInfo
                      (<| name := n ; levelParams := [] ; type := CL_Expr_sort CL_Level_zero |> : CL_ConstantVal))
                 (CL_Semantics_quotNeeds k) ;
       tables := [] |>
End

(* Lean: ConLeche.Semantics.quotStub_find  Semantics_DeclWF.lean:106 *)
Theorem CL_Semantics_quotStub_find:
  !(k:CL_QuotKind) (n:CL_Name).
    IS_SOME (CL_Env_findQ (CL_Semantics_quotStub k) n) ==> MEM n (CL_Semantics_quotNeeds k)
Proof
  simp [CL_Semantics_quotStub_def, CL_Env_findQ_def] >> rpt gen_tac >>
  qspec_tac (`CL_Semantics_quotNeeds k`, `ns`) >> Induct >>
  rw [FIND_thm, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  IF_CASES_TAC >> fs []
QED

(* Lean: ConLeche.Semantics.notDefnB  Semantics_DeclWF.lean:117 *)
Definition CL_Semantics_notDefnB_def:
  ((CL_Semantics_notDefnB : CL_ConstantInfo -> bool) (CL_ConstantInfo_defnInfo _ _ _) <=> F) /\
  ((CL_Semantics_notDefnB : CL_ConstantInfo -> bool) _ <=> T)
End

(* Lean: ConLeche.Semantics.fireNotNestedB  Semantics_DeclWF.lean:122 *)
Definition CL_Semantics_fireNotNestedB_def:
  ((CL_Semantics_fireNotNestedB : CL_RecRuleFire -> bool) (CL_RecRuleFire_nested _ _) <=> F) /\
  ((CL_Semantics_fireNotNestedB : CL_RecRuleFire -> bool) _ <=> T)
End

(* Lean: ConLeche.Semantics.recRulesOkB  Semantics_DeclWF.lean:127 *)
Definition CL_Semantics_recRulesOkB_def:
  ((CL_Semantics_recRulesOkB : CL_Env -> CL_ConstantInfo -> bool) (E0:CL_Env)
     (CL_ConstantInfo_recInfo cv _ _ _ rules) <=>
     EVERY
       (\(r:CL_RecRule).
          (((~CL_Expr_hasFvar r.rhs /\ CL_Expr_allLevelParamsDefined cv.levelParams r.rhs) /\
            CL_Expr_constsResolve E0 r.rhs) /\
           CL_Expr_looseBVarsBounded 0 r.rhs) /\
          CL_Semantics_fireNotNestedB r.fire)
       rules) /\
  ((CL_Semantics_recRulesOkB : CL_Env -> CL_ConstantInfo -> bool) (E0:CL_Env) _ <=> T)
End

(* Lean: ConLeche.Semantics.ruleWF_atLps  Semantics_DeclWF.lean:135 *)
Theorem CL_Semantics_ruleWF_atLps:
  !(pin:CL_ConstantInfo) (ps:CL_Name list).
    CL_recRulesBindB pin ==> CL_RuleWF (CL_ConstantInfo_atLps pin ps)
Proof
  Cases >> simp [CL_RuleWF_def, CL_recRulesBindB_def, CL_ConstantInfo_atLps_def,
                CL_ConstantInfo_toConstantVal_def, EVERY_MEM, MEM_MAP] >>
  rw [] >> gvs [CL_stripLams_instantiateLevelParams, IS_SOME_MAP] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.constWF_atLps  Semantics_DeclWF.lean:153 *)
Theorem CL_Semantics_constWF_atLps:
  !(E:CL_Env) (E0:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ E0 n) ==> IS_SOME (CL_Env_findQ E n)) ==>
    (!(pin:CL_ConstantInfo) (ps:CL_Name list).
       LENGTH (CL_ConstantInfo_toConstantVal pin).levelParams = LENGTH ps ==>
       ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal pin).type ==>
       CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal pin).levelParams
         (CL_ConstantInfo_toConstantVal pin).type ==>
       CL_Expr_constsResolve E0 (CL_ConstantInfo_toConstantVal pin).type ==>
       CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal pin).type ==>
       CL_Semantics_notDefnB pin ==>
       CL_Semantics_recRulesOkB E0 pin ==>
       CL_ConstWF E (CL_ConstantInfo_atLps pin ps))
Proof
  rpt gen_tac >> strip_tac >>
  rpt (FIRST [gen_tac,disch_tac]) >>
  drule CL_Expr_constsResolve_of_find >> strip_tac >>
  Cases_on `pin` >>
  gvs [CL_ConstWF_def, CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def,
       CL_ConstantVal_atLps_def, CL_Semantics_notDefnB_def, CL_Semantics_recRulesOkB_def,
       CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_constsResolve_instantiateLevelParams,
       CL_Expr_looseBVarsBounded_instantiateLevelParams, EVERY_MEM, MEM_MAP] >>
  TRY (metis_tac [CL_Verify_expr_defined_ren] >> NO_TAC) >>
  conj_tac >- metis_tac [CL_Verify_expr_defined_ren] >>
  gen_tac >> strip_tac >> gvs [] >>
  qpat_x_assum `!r. MEM r _ ==> _` (drule_then strip_assume_tac) >>
  simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_constsResolve_instantiateLevelParams,
        CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  conj_tac >- metis_tac [CL_Verify_expr_defined_ren] >>
  rpt strip_tac >> Cases_on `rl.fire` >>
  gvs [CL_RecRuleFire_atLps_def, CL_Semantics_fireNotNestedB_def]
QED

(* Lean: ConLeche.Semantics.quotPin_facts  Semantics_DeclWF.lean:200 *)
Theorem CL_Semantics_quotPin_facts:
  !(k:CL_QuotKind).
    ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal (CL_quotPin k)).type /\
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal (CL_quotPin k)).levelParams
      (CL_ConstantInfo_toConstantVal (CL_quotPin k)).type /\
    CL_Expr_constsResolve (CL_Semantics_quotStub k) (CL_ConstantInfo_toConstantVal (CL_quotPin k)).type /\
    CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal (CL_quotPin k)).type /\
    CL_Semantics_notDefnB (CL_quotPin k) /\
    CL_Semantics_recRulesOkB (CL_Semantics_quotStub k) (CL_quotPin k) /\
    CL_recRulesBindB (CL_quotPin k)
Proof
  Cases >> EVAL_TAC
QED

(* Lean: ConLeche.Semantics.declQuotRun_envWF  Semantics_DeclWF.lean:212 *)
Theorem CL_Semantics_declQuotRun_envWF:
  !(env:CL_Env) (env2:CL_Env) (k:CL_QuotKind) (cv:CL_ConstantVal).
    CL_EnvWF env ==> CL_Semantics_DeclQuotRun env k cv env2 ==> CL_EnvWF env2
Proof
  rpt gen_tac >> simp [CL_Semantics_DeclQuotRun_def, CL_quotPinHit_def] >>
  rpt strip_tac >> gvs [] >>
  `!n. MEM n (CL_Semantics_quotNeeds k) /\ n <> CL_ConstantInfo_name (CL_quotPin k) ==>
       IS_SOME (CL_Env_findQ env n)` by
    (Cases_on `k` >> gvs [CL_Semantics_quotNeeds_def, CL_quotPredsOk_def] >> metis_tac []) >>
  `!n. IS_SOME (CL_Env_findQ (CL_Semantics_quotStub k) n) ==>
       IS_SOME (CL_Env_findQ <|consts := CL_quotAt k cv :: env.consts; tables := env.tables|> n)` by
    (rpt strip_tac >> drule_then assume_tac CL_Semantics_quotStub_find >>
     Cases_on `CL_ConstantInfo_name (CL_quotPin k) = n` >>
     gvs [CL_Env_findQ_def, FIND_thm, CL_quotAt_def, CL_Verify_atLps_name] >>
     metis_tac []) >>
  irule CL_EnvWF_cons >>
  simp [CL_quotAt_def] >> rpt conj_tac
  >~ [`CL_litShapeOk _`] >- (irule CL_litShapeOk_of_not_lit >> simp [CL_Verify_atLps_name] >> Cases_on `k` >> EVAL_TAC >>
      CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV CL_Char_ofNatAux_eq_compute)) >> EVAL_TAC)
  >~ [`CL_ConstWF _ _`] >- (irule CL_Semantics_constWF_atLps >> rpt conj_tac >>
      TRY (qexists_tac `CL_Semantics_quotStub k`) >>
      metis_tac [CL_Semantics_quotPin_facts, CL_quotAt_def])
  >~ [`CL_IndWF _`] >- (Cases_on `k` >>
      simp [CL_IndWF_def, CL_quotPin_def, CL_BasisKind_decls_def, CL_QuotKind_slot_def,
            CL_quotBasis_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
            CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def, CL_quotIndA_def, CL_quotSoundA_def,
            CL_ConstantInfo_atLps_def])
  >~ [`CL_CtorWF _`] >- (Cases_on `k` >>
      simp [CL_CtorWF_def, CL_quotPin_def, CL_BasisKind_decls_def, CL_QuotKind_slot_def,
            CL_quotBasis_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
            CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def, CL_quotIndA_def, CL_quotSoundA_def,
            CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
            CL_Expr_piResult_instantiateLevelParams, CL_Expr_getAppFn_instantiateLevelParams,
            CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_ap2_def, CL_BasisDSL_cnst_def,
            CL_Expr_piResult_def, CL_Expr_getAppFn_def, CL_Expr_instantiateLevelParams_def])
  >> metis_tac [CL_Semantics_ruleWF_atLps, CL_Semantics_quotPin_facts]
QED

(* Lean: ConLeche.Semantics.declWFStepRun  Semantics_DeclWF.lean:254 *)
Theorem CL_Semantics_declWFStepRun:
  !(FF:num) (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool) (env:CL_Env) (d:CL_Declaration) (env2:CL_Env).
    (!(block:CL_ConstantInfo list) (nP:num) (envI:CL_Env). Ind block nP envI ==> CL_EnvWF envI) ==>
    CL_EnvWF env ==>
    CL_Semantics_DeclKindRun FF Ind env d env2 ==>
    CL_EnvWF env2
Proof
  rpt gen_tac >> ntac 2 strip_tac >> Cases_on `d` >>
  simp [CL_Semantics_DeclKindRun_def, CL_Semantics_DeclDefnRun_def,
        CL_Semantics_DeclThmRun_def, CL_Semantics_DeclOpaqueRun_def,
        CL_Semantics_DeclAxiomRun_def] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [CL_Semantics_ConstantValRun_envWF_defn, CL_Semantics_ConstantValRun_envWF_thm,
             CL_Semantics_ConstantValRun_envWF_axiom, CL_Semantics_declQuotRun_envWF]
QED

(* Lean: ConLeche.Semantics.declRun_envWF  Semantics_DeclWF.lean:284 *)
Theorem CL_Semantics_declRun_envWF:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration).
    CL_EnvWF env ==>
    CL_Semantics_DeclRun FF (CL_Semantics_DeclIndRunDispatchK FF env) env d env2 ==>
    CL_EnvWF env2
Proof
  rw [CL_Semantics_DeclRun_def] >>
  irule (Q.SPECL [`FF`, `CL_Semantics_DeclIndRunDispatchK FF env`, `env`, `d`, `env2`]
         CL_Semantics_declWFStepRun) >>
  qexistsl_tac [`FF`, `d`, `env`] >>
  simp [CL_Semantics_DeclIndRunDispatchK_def] >>
  rpt gen_tac >> Cases_on `CL_readBlock nP block` >> simp [] >>
  metis_tac [CL_Semantics_blockRun_envWF]
QED
