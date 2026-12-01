Theory Frag_IotaRead_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8

(* Lean: Fragment.Expr.piCount_mkPis  IotaRead.lean:44 *)
Theorem Expr_piCount_mkPis:
  !Gamma b. Expr_piCount (Expr_mkPis Gamma b) = Expr_piCount b + LENGTH Gamma
Proof
  Induct >> simp[Expr_mkPis_def, Expr_piCount_def]
QED

(* Lean: Fragment.Expr.piConcl_mkPis  IotaRead.lean:49 *)
Theorem Expr_piConcl_mkPis:
  !Gamma b. Expr_piConcl (Expr_mkPis Gamma b) = Expr_piConcl b
Proof
  Induct >> simp[Expr_mkPis_def, Expr_piConcl_def]
QED

Theorem iotaread_mkPis_append[local]:
  !Gamma Delta b. Expr_mkPis (Gamma ++ Delta) b = Expr_mkPis Delta (Expr_mkPis Gamma b)
Proof
  Induct >> simp[Expr_mkPis_def]
QED

(* Lean: Fragment.Expr.piDom?_mkPis_lt  IotaRead.lean:53 *)
Theorem Expr_piDomQ_mkPis_lt:
  !Gamma b q. q < LENGTH Gamma ==>
    Expr_piDomQ (Expr_mkPis Gamma b) q = oEL q (REVERSE Gamma)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  simp[REVERSE_SNOC, REVERSE_APPEND, Once SNOC_APPEND, iotaread_mkPis_append, Expr_mkPis_def] >>
  rpt strip_tac >> rename1 `oEL j _` >> Cases_on `j` >> fs[Expr_piDomQ_def, oEL_def]
QED

(* Lean: Fragment.Expr.piDom?_mkPis_lt.piDom?_mkPis_ge  IotaRead.lean:67 *)
Theorem Expr_piDomQ_mkPis_lt_piDomQ_mkPis_ge:
  !Gamma b q. Expr_piDomQ (Expr_mkPis Gamma b) (LENGTH Gamma + q) = Expr_piDomQ b q
Proof
  Induct >> asm_simp_tac bool_ss [Expr_mkPis_def, LENGTH, ADD_CLAUSES] >>
  rpt gen_tac >> once_rewrite_tac[ADD_SUC] >>
  asm_simp_tac bool_ss [Expr_piDomQ_def]
QED

(* Lean: Fragment.Expr.head_mkAppN  IotaRead.lean:75 *)
Theorem Expr_head_mkAppN:
  !f args. Expr_head (Expr_mkAppN f args) = Expr_head f
Proof
  rewrite_tac[Expr_mkAppN_def] >> Induct_on `args` >> simp[Expr_head_def]
QED

(* Lean: Fragment.Expr.args_mkAppN  IotaRead.lean:79 *)
Theorem Expr_args_mkAppN:
  !f args. Expr_args (Expr_mkAppN f args) = Expr_args f ++ args
Proof
  rewrite_tac[Expr_mkAppN_def] >> Induct_on `args` >> simp[Expr_args_def, APPEND_ASSOC]
QED

(* Lean: Fragment.Expr.args_bvar  IotaRead.lean:83 *)
Theorem Expr_args_bvar:
  !k. Expr_args (Expr_bvar k) = []
Proof
  simp[Expr_args_def]
QED

(* Lean: Fragment.Expr.mkAppN_bvar_cases  IotaRead.lean:85 *)
Theorem Expr_mkAppN_bvar_cases:
  !k args. Expr_mkAppN (Expr_bvar k) args = Expr_bvar k \/
    (?f a. Expr_mkAppN (Expr_bvar k) args = Expr_app f a)
Proof
  gen_tac >> ho_match_mp_tac SNOC_INDUCT >>
  simp[SNOC_APPEND, Expr_mkAppN_def, FOLDL_APPEND]
QED

(* Lean: Fragment.Expr.piConcl_mkAppN_bvar  IotaRead.lean:93 *)
Theorem Expr_piConcl_mkAppN_bvar:
  !k args. Expr_piConcl (Expr_mkAppN (Expr_bvar k) args) = Expr_mkAppN (Expr_bvar k) args
Proof
  rpt gen_tac >>
  qspecl_then [`k`,`args`] strip_assume_tac Expr_mkAppN_bvar_cases >>
  asm_rewrite_tac[Expr_piConcl_def]
QED

(* Lean: Fragment.Expr.piCount_mkAppN_bvar  IotaRead.lean:97 *)
Theorem Expr_piCount_mkAppN_bvar:
  !k args. Expr_piCount (Expr_mkAppN (Expr_bvar k) args) = 0
Proof
  rpt gen_tac >>
  qspecl_then [`k`,`args`] strip_assume_tac Expr_mkAppN_bvar_cases >>
  asm_rewrite_tac[Expr_piCount_def]
QED

(* Lean: Fragment.Expr.headVar?_mkAppN_bvar  IotaRead.lean:100 *)
Theorem Expr_headVarQ_mkAppN_bvar:
  !k args. Expr_headVarQ (Expr_mkAppN (Expr_bvar k) args) = SOME k
Proof
  simp[Expr_headVarQ_def, Expr_head_mkAppN, Expr_head_def]
QED

Theorem iotaread_consList_append[local]:
  !vs ws rho. consList (vs ++ ws) rho = consList vs (consList ws rho)
Proof
  Induct >> simp[consList_def]
QED

Theorem iotaread_piBodyV_mkPis[local]:
  !Gamma b vs rho. LENGTH vs = LENGTH Gamma ==>
    piBodyV rho (Expr_mkPis Gamma b) vs = SOME (b, consList (REVERSE vs) rho)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  simp[Once SNOC_APPEND, iotaread_mkPis_append, Expr_mkPis_def] >>
  conj_tac >- simp[piBodyV_def, consList_def] >>
  rpt strip_tac >> Cases_on `vs` >>
  fs[piBodyV_def, iotaread_consList_append, consList_def]
QED

(* Lean: Fragment.Expr.piBodyV_mkPis_at  IotaRead.lean:104 *)
Theorem Expr_piBodyV_mkPis_at:
  !Gamma b A q. oEL q (REVERSE Gamma) = SOME A ==>
    !vs : 'V list. LENGTH vs = q ==>
    !rho. ?B. piBodyV rho (Expr_mkPis Gamma b) vs =
      SOME (Expr_pi A B, consList (REVERSE vs) rho)
Proof
  rpt strip_tac >>
  `?prefix suffix. REVERSE Gamma = prefix ++ A :: suffix /\ LENGTH prefix = q` by
    (qpat_x_assum `oEL q _ = _` (strip_assume_tac o REWRITE_RULE[oEL_EQ_EL]) >>
     qexistsl_tac [`TAKE q (REVERSE Gamma)`, `DROP (SUC q) (REVERSE Gamma)`] >>
     conj_tac
     >- (`DROP q (REVERSE Gamma) = A :: DROP (SUC q) (REVERSE Gamma)` by
           metis_tac[DROP_CONS_EL] >>
         pop_assum (fn th => rewrite_tac[GSYM th, listTheory.TAKE_DROP])) >>
     irule LENGTH_TAKE >> simp[LESS_IMP_LESS_OR_EQ]) >>
  qpat_x_assum `REVERSE Gamma = _` (mp_tac o AP_TERM ``REVERSE : Expr list -> Expr list``) >>
  pure_rewrite_tac[REVERSE_REVERSE, REVERSE_APPEND, REVERSE_DEF, APPEND_ASSOC, APPEND] >>
  disch_then SUBST1_TAC >>
  qexists_tac `Expr_mkPis (REVERSE suffix) b` >>
  simp[iotaread_mkPis_append, Expr_mkPis_def, iotaread_piBodyV_mkPis]
QED

(* Lean: Fragment.conclV_mkPis  IotaRead.lean:128 *)
Theorem conclV_mkPis:
  !L : 'V lib. SetLib L ==>
    !Gamma b rho. conclV L rho (Expr_mkPis Gamma b) =
      conclV L (consList (REPLICATE (LENGTH Gamma) L.pt) rho) b
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp[Expr_mkPis_def, conclV_def] >> rpt gen_tac >>
  `REPLICATE (SUC (LENGTH Gamma)) L.pt = REPLICATE (LENGTH Gamma) L.pt ++ [L.pt]` by
    simp[GSYM SNOC_APPEND] >>
  simp[iotaread_consList_append, consList_def]
QED

(* Lean: Fragment.conclV_mkAppN_bvar  IotaRead.lean:134 *)
Theorem conclV_mkAppN_bvar:
  !L : 'V lib. SetLib L ==>
    !rho k args. conclV L rho (Expr_mkAppN (Expr_bvar k) args) =
      (Expr_mkAppN (Expr_bvar k) args, rho)
Proof
  rpt strip_tac >>
  qspecl_then [`k`,`args`] strip_assume_tac Expr_mkAppN_bvar_cases >>
  asm_rewrite_tac[conclV_def]
QED
