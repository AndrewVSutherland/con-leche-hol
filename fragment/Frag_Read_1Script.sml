Theory Frag_Read_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1

(* Lean: Fragment.AgreeOn  Read.lean:49 *)
Definition AgreeOn_def:
  AgreeOn env (M : Name -> num list -> 'V) M' <=> !c. IS_SOME (Env_findQ env c) ==> !ls. M c ls = M' c ls
End

Theorem read_SetLib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.interp_spec  Read.lean:53 *)
Theorem interp_spec:
  IndLib L ==> Expr_Scoped env ps k e ==> AgreeOn env M M' ==>
  (!n. MEM n ps ==> phi n = phi' n) ==> (!i. i < k ==> rho i = rho' i) ==>
  interp L M phi rho e = interp L M' phi' rho' e
Proof
  rw[Expr_Scoped_def, AgreeOn_def] >>
  `SetLib L` by metis_tac[read_SetLib] >>
  `interp L M phi rho e = interp L M phi rho' e` by metis_tac[interp_closedAt] >>
  `interp L M phi rho' e = interp L M phi' rho' e` by metis_tac[interp_lparams] >>
  metis_tac[interp_consts]
QED

(* Lean: Fragment.CtxAgree  Read.lean:74 *)
Definition CtxAgree_def:
  CtxAgree L M M' phi phi' rho rho' Gamma <=>
  !i AA. oEL i Gamma = SOME AA ==> !vs. FitsVals L M phi rho (DROP (i + 1) Gamma) vs ==>
  interp L M phi (consList vs rho) AA = interp L M' phi' (consList vs rho') AA
End

(* Lean: Fragment.CtxAgree_cons  Read.lean:82 *)
Theorem CtxAgree_cons:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' (AA :: Gamma) ==> CtxAgree L M M' phi phi' rho rho' Gamma /\ (!vs.
    FitsVals L M phi rho Gamma vs ==> interp L M phi (consList vs rho) AA = interp L M' phi' (consList vs rho') AA)
Proof
  simp[CtxAgree_def] >> rpt strip_tac
  >- (rename1 `oEL i Gamma = SOME BB` >>
      qpat_x_assum `!j B. _` (qspecl_then [`SUC i`,`BB`] mp_tac) >>
      fs[oEL_def, DROP, GSYM ADD1] >> metis_tac[])
  >- (qpat_x_assum `!j B. _` (qspecl_then [`0`,`AA`] mp_tac) >>
      simp[oEL_def, DROP] >> metis_tac[])
QED

(* Lean: Fragment.CtxAgree.of_cons  Read.lean:91 *)
Theorem CtxAgree_of_cons:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Gamma ==> (!vs. FitsVals L M phi rho Gamma vs ==> interp L M phi
    (consList vs rho) AA = interp L M' phi' (consList vs rho') AA) ==> CtxAgree L M M' phi phi' rho rho' (AA ::
    Gamma)
Proof
  simp[CtxAgree_def] >> rpt gen_tac >> rpt disch_tac >>
  Cases_on `i` >> gvs[oEL_def, DROP, GSYM ADD1] >> metis_tac[]
QED

(* Lean: Fragment.FitsVals_congr₂  Read.lean:101 *)
Theorem FitsVals_congr2:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Gamma ==> (FitsVals L M phi rho Gamma vs <=> FitsVals L M' phi'
    rho' Gamma vs)
Proof
  qid_spec_tac `vs` >> Induct_on `Gamma` >> Cases_on `vs` >>
  simp[FitsVals_def] >> rpt strip_tac >>
  drule_all CtxAgree_cons >> strip_tac >>
  `FitsVals L M phi rho Gamma t <=> FitsVals L M' phi' rho' Gamma t` by metis_tac[] >>
  metis_tac[]
QED

(* Lean: Fragment.CtxAgree.ty  Read.lean:117 *)
Theorem CtxAgree_ty:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Gamma ==> CtxTy L M phi rho Gamma ==> CtxTy L M' phi' rho' Gamma
Proof
  Induct_on `Gamma` >> simp[CtxTy_def] >> rpt strip_tac >>
  drule_all CtxAgree_cons >> strip_tac
  >- metis_tac[]
  >- (`FitsVals L M phi rho Gamma vs` by metis_tac[FitsVals_congr2] >> metis_tac[])
QED

(* Lean: Fragment.piCtx_congr₂  Read.lean:128 *)
Theorem piCtx_congr2:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Gamma ==> (!vs. FitsVals L M phi rho Gamma vs ==> FF (consList vs
    rho) = GG (consList vs rho')) ==>
  piCtx L M phi rho Gamma FF = piCtx L M' phi' rho' Gamma GG
Proof
  qid_spec_tac `GG` >> qid_spec_tac `FF` >> Induct_on `Gamma`
  >- (simp[piCtx_def, FitsVals_def] >> rpt strip_tac >>
      first_x_assum (qspec_then `[]` mp_tac) >> simp[FitsVals_def, consList_nil]) >>
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by metis_tac[read_SetLib] >>
  drule_all CtxAgree_cons >> strip_tac >>
  simp[piCtx_cons] >> first_x_assum irule >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  `interp L M' phi' (consList vs rho') h = interp L M phi (consList vs rho) h`
    by metis_tac[] >>
  BETA_TAC >> qpat_x_assum `interp L M' phi' _ h = _` (fn th => PURE_REWRITE_TAC[th]) >>
  irule SetLib_piV_congr >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!ws. FitsVals L M phi rho (h::Gamma) ws ==> _`
    (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_cons]
QED

(* Lean: Fragment.lamCtx_congr₂  Read.lean:144 *)
Theorem lamCtx_congr2:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Gamma ==> (!vs. FitsVals L M phi rho Gamma vs ==> FF (consList vs
    rho) = GG (consList vs rho')) ==>
  lamCtx L M phi rho Gamma FF = lamCtx L M' phi' rho' Gamma GG
Proof
  qid_spec_tac `GG` >> qid_spec_tac `FF` >> Induct_on `Gamma`
  >- (simp[lamCtx_def, FitsVals_def] >> rpt strip_tac >>
      first_x_assum (qspec_then `[]` mp_tac) >> simp[FitsVals_def, consList_nil]) >>
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by metis_tac[read_SetLib] >>
  drule_all CtxAgree_cons >> strip_tac >>
  simp[lamCtx_cons] >> first_x_assum irule >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  `interp L M' phi' (consList vs rho') h = interp L M phi (consList vs rho) h`
    by metis_tac[] >>
  BETA_TAC >> qpat_x_assum `interp L M' phi' _ h = _` (fn th => PURE_REWRITE_TAC[th]) >>
  irule SetLib_lamV_congr >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!ws. FitsVals L M phi rho (h::Gamma) ws ==> _`
    (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_cons]
QED

(* Lean: Fragment.CtxAgree_append  Read.lean:160 *)
Theorem CtxAgree_append:
  IndLib L ==> CtxAgree L M M' phi phi' rho rho' Delta ==>
  (!ws. FitsVals L M phi rho Delta ws ==> CtxAgree L M M' phi phi' (consList ws rho) (consList ws rho') Gamma) ==>
  CtxAgree L M M' phi phi' rho rho' (Gamma ++ Delta)
Proof
  Induct_on `Gamma` >> simp[] >> rpt strip_tac >>
  irule CtxAgree_of_cons >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `LENGTH vs = LENGTH (Gamma ++ Delta)` by metis_tac[FitsVals_length, read_SetLib] >>
      `LENGTH (TAKE (LENGTH (Gamma:Expr list)) vs) = LENGTH (Gamma:Expr list)` by simp[] >>
      `SetLib L` by metis_tac[read_SetLib] >>
      mp_tac (Q.SPECL [`M`,`phi`,`rho`,`Gamma`,`Delta`,`TAKE (LENGTH (Gamma:Expr list)) vs`,
                       `DROP (LENGTH (Gamma:Expr list)) vs`] (UNDISCH (Q.SPEC `L` (GEN_ALL FitsVals_append)))) >>
      fs[] >> strip_tac >>
      `CtxAgree L M M' phi phi' (consList (DROP (LENGTH (Gamma:Expr list)) vs) rho)
        (consList (DROP (LENGTH (Gamma:Expr list)) vs) rho') (h::Gamma)` by metis_tac[] >>
      drule_all CtxAgree_cons >> strip_tac >>
      qpat_x_assum `!ws. FitsVals L M phi (consList _ _) Gamma ws ==> _`
        (qspec_then `TAKE (LENGTH (Gamma:Expr list)) vs` mp_tac) >>
      `!r. consList (TAKE (LENGTH (Gamma:Expr list)) vs) (consList (DROP (LENGTH (Gamma:Expr list)) vs) r) = consList vs r`
        by (once_rewrite_tac[GSYM consList_append] >> simp[]) >> simp[])
  >- (first_x_assum irule >> simp[] >> metis_tac[CtxAgree_cons])
QED

(* Lean: Fragment.lamCtx_append  Read.lean:181 *)
Theorem lamCtx_append:
  IndLib L ==> lamCtx L M phi rho (Gamma ++ Delta) FF = lamCtx L M phi rho Delta (\rho'. lamCtx L M phi rho' Gamma
    FF)
Proof
  qid_spec_tac `FF` >> Induct_on `Gamma` >> simp[lamCtx_def, ETA_AX]
QED

(* Lean: Fragment.WellDenoted_mkAppN'  Read.lean:197 *)
Theorem WellDenoted_mkAppN':
  IndLib L ==> WellDenoted L M phi rho (Expr_mkAppN f args) ==>
  WellDenoted L M phi rho f /\ (!a. MEM a args ==> WellDenoted L M phi rho a)
Proof
  qid_spec_tac `f` >> Induct_on `args`
  >- simp[Expr_mkAppN_def] >>
  simp[Expr_mkAppN_cons] >> rpt strip_tac >>
  `SetLib L` by metis_tac[read_SetLib] >>
  metis_tac[WellDenoted_app]
QED

(* Lean: Fragment.interp_mkAppN_head_ne_pt  Read.lean:213 *)
Theorem interp_mkAppN_head_ne_pt:
  IndLib L ==> interp L M phi rho (Expr_mkAppN f args) <> L.pt ==> interp L M phi rho f <> L.pt
Proof
  qid_spec_tac `f` >> Induct_on `args`
  >- simp[Expr_mkAppN_def] >>
  simp[Expr_mkAppN_cons] >> rpt strip_tac >>
  `SetLib L` by metis_tac[read_SetLib] >>
  `!a. L.app L.pt a = L.pt` by fs[SetLib_def] >>
  metis_tac[interp_app]
QED

(* Lean: Fragment.appList_of_wd  Read.lean:224 *)
Theorem appList_of_wd:
  IndLib L ==> WellDenoted L M phi rho (Expr_mkAppN f args) ==>
  interp L M phi rho (Expr_mkAppN f args) <> L.pt ==>
  interp L M phi rho f = lamCtx L M phi rho0 Gamma FF ==> LENGTH args = LENGTH Gamma ==>
  FitsVals L M phi rho0 Gamma (REVERSE (MAP (interp L M phi rho) args)) /\
  interp L M phi rho (Expr_mkAppN f args) = FF (consList (REVERSE (MAP (interp L M phi rho) args)) rho0)
Proof
  qid_spec_tac `FF` >> qid_spec_tac `Gamma` >> qid_spec_tac `rho0` >> qid_spec_tac `f` >>
  Induct_on `args`
  >- (rpt gen_tac >> Cases_on `Gamma` >> simp[Expr_mkAppN_def, lamCtx_def, FitsVals_def, consList_def]) >>
  rpt gen_tac >> simp[Expr_mkAppN_cons] >> rpt disch_tac >>
  rename1 `Expr_mkAppN (Expr_app f a) args` >>
  `SetLib L` by metis_tac[read_SetLib] >>
  `WellDenoted L M phi rho (Expr_app f a)` by metis_tac[WellDenoted_mkAppN'] >>
  `interp L M phi rho (Expr_app f a) <> L.pt` by metis_tac[interp_mkAppN_head_ne_pt] >>
  `!x. L.app L.pt x = L.pt` by fs[SetLib_def] >>
  `interp L M phi rho f <> L.pt` by metis_tac[interp_app] >>
  `SetLib_AppliesTo L (interp L M phi rho f) (interp L M phi rho a)` by metis_tac[WellDenoted_app] >>
  `?Gs A. Gamma = Gs ++ [A]` by
    (qspec_then `Gamma` strip_assume_tac SNOC_CASES >> fs[SNOC_APPEND] >> metis_tac[]) >>
  gvs[] >>
  `interp L M phi rho f = SetLib_lamV L (interp L M phi rho0 A)
      (\x. lamCtx L M phi (cons x rho0) Gs FF)` by simp[lamCtx_append, lamCtx_def] >>
  `interp L M phi rho f = L.graph (\x. lamCtx L M phi (cons x rho0) Gs FF)
      (interp L M phi rho0 A)` by metis_tac[SetLib_lamV_eq_graph] >>
  `L.Mem (interp L M phi rho a) (interp L M phi rho0 A)` by metis_tac[SetLib_appliesTo_graph] >>
  `interp L M phi rho (Expr_app f a) = lamCtx L M phi (cons (interp L M phi rho a) rho0) Gs FF` by
    (qpat_assum `SetLib L` (fn th => PURE_REWRITE_TAC[MATCH_MP (SPEC_ALL interp_app) th]) >>
     qpat_x_assum `interp L M phi rho f = SetLib_lamV L _ _` (fn th => PURE_REWRITE_TAC[th]) >>
     simp[SetLib_app_lamV]) >>
  qpat_x_assum `!f r G FF. _` (qspecl_then [`Expr_app f a`,`cons (interp L M phi rho a) rho0`,`Gs`,`FF`] mp_tac) >>
  `LENGTH args = LENGTH Gs` by decide_tac >>
  simp[] >> strip_tac >> simp[REVERSE_DEF, consList_append, consList_def] >>
  mp_tac (Q.SPECL [`M`,`phi`,`rho0`,`Gs`,`[A]`,`REVERSE (MAP (interp L M phi rho) args)`,
                  `[interp L M phi rho a]`] (UNDISCH (Q.SPEC `L` (GEN_ALL FitsVals_append)))) >>
  simp[FitsVals_def, consList_def]
QED

(* Lean: Fragment.lamCtx_mem_piCtx_if  Read.lean:269 *)
Theorem lamCtx_mem_piCtx_if:
  IndLib L ==> (~c ==> !vs. FitsVals L M phi rho Gamma vs ==> L.Mem (FF (consList vs rho)) (GG (consList vs rho)))
    ==>
  (c ==> !vs. FitsVals L M phi rho Gamma vs ==> L.Mem L.pt (GG (consList vs rho))) ==>
  (!vs. FitsVals L M phi rho Gamma vs ==> SetLib_IsTy L (GG (consList vs rho))) ==>
  L.Mem (lamCtx L M phi rho Gamma (\rho'. if c then L.pt else FF rho')) (piCtx L M phi rho Gamma GG)
Proof
  rpt strip_tac >> irule lamCtx_mem_piCtx >> simp[read_SetLib] >>
  Cases_on `c` >> fs[]
QED

(* Lean: Fragment.SpineOk_append_single  Read.lean:286 *)
Theorem SpineOk_append_single:
  IndLib L ==> (SpineOk L f (ws ++ [v]) <=> SpineOk L f ws /\ SetLib_AppliesTo L (appList L f ws) v)
Proof
  qid_spec_tac `f` >> Induct_on `ws` >> simp[SpineOk_def, appList_def] >> metis_tac[]
QED
