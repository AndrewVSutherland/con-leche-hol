Theory Frag_Ctx_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1

(* Lean: Fragment.interp_mkPis  Ctx.lean:207 *)
Theorem interp_mkPis:
  SetLib L ==> !M phi Gamma b rho.
  interp L M phi rho (Expr_mkPis Gamma b) =
    piCtx L M phi rho Gamma (\rho'. interp L M phi rho' b)
Proof
  strip_tac >> ntac 2 gen_tac >> Induct_on `Gamma` >>
  simp[Expr_mkPis_def, piCtx_def, interp_pi]
QED

(* Lean: Fragment.interp_mkLams  Ctx.lean:218 *)
Theorem interp_mkLams:
  SetLib L ==> !M phi Gamma b rho.
  interp L M phi rho (Expr_mkLams Gamma b) =
    lamCtx L M phi rho Gamma (\rho'. interp L M phi rho' b)
Proof
  strip_tac >> ntac 2 gen_tac >> Induct_on `Gamma` >>
  simp[Expr_mkLams_def, lamCtx_def, interp_lam]
QED

(* Lean: Fragment.piCtx_congr  Ctx.lean:229 *)
Theorem piCtx_congr:
  SetLib L ==> !M phi rho Gamma FF G.
  (!vs. FitsVals L M phi rho Gamma vs ==> FF (consList vs rho) = G (consList vs rho)) ==>
  piCtx L M phi rho Gamma FF = piCtx L M phi rho Gamma G
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[piCtx_def, FitsVals_def, consList_def])
  >> rw[piCtx_def] >> first_x_assum irule >> BETA_TAC >>
  rpt strip_tac >> irule SetLib_piV_congr >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_def]
QED

(* Lean: Fragment.lamCtx_congr  Ctx.lean:239 *)
Theorem lamCtx_congr:
  SetLib L ==> !M phi rho Gamma FF G.
  (!vs. FitsVals L M phi rho Gamma vs ==> FF (consList vs rho) = G (consList vs rho)) ==>
  lamCtx L M phi rho Gamma FF = lamCtx L M phi rho Gamma G
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[lamCtx_def, FitsVals_def, consList_def])
  >> rw[lamCtx_def] >> first_x_assum irule >> BETA_TAC >>
  rpt strip_tac >> irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_def]
QED

(* Lean: Fragment.lamCtx_mem_piCtx  Ctx.lean:249 *)
Theorem lamCtx_mem_piCtx:
  SetLib L ==> !M phi rho Gamma FF G.
  (!vs. FitsVals L M phi rho Gamma vs ==> L.Mem (FF (consList vs rho)) (G (consList vs rho))) ==>
  (!ws. FitsVals L M phi rho Gamma ws ==> SetLib_IsTy L (G (consList ws rho))) ==>
  L.Mem (lamCtx L M phi rho Gamma FF) (piCtx L M phi rho Gamma G)
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> qpat_x_assum `!vs. _ ==> L.Mem _ _` (qspec_then `[]` mp_tac) >>
      simp[lamCtx_def, piCtx_def, FitsVals_def, consList_def])
  >> rw[lamCtx_def, piCtx_def] >> first_x_assum irule >> simp[] >>
  conj_tac >> rpt strip_tac >> simp[SetLib_IsTy_piV] >>
  qspecl_then [`L`, `interp L M phi (consList vs rho) h`,
    `\x. FF (cons x (consList vs rho))`, `\x. G (cons x (consList vs rho))`]
    irule SetLib_lamV_mem >> simp[] >> conj_tac >> rpt strip_tac >>
  `FitsVals L M phi rho (h::Gamma) (x::vs)` by simp[FitsVals_def] >>
  qpat_assum `!vs. _ ==> L.Mem _ _` (qspec_then `x::vs` assume_tac) >>
  qpat_assum `!ws. _ ==> SetLib_IsTy _ _` (qspec_then `x::vs` assume_tac) >>
  fs[consList_def] >> metis_tac[]
QED

(* Lean: Fragment.appList_mem_of_piCtx  Ctx.lean:263 *)
Theorem appList_mem_of_piCtx:
  SetLib L ==> !M phi rho Gamma G f vs.
  L.Mem f (piCtx L M phi rho Gamma G) ==> FitsVals L M phi rho Gamma vs ==>
  L.Mem (appList L f (REVERSE vs)) (G (consList vs rho))
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma` >> rpt gen_tac >> Cases_on `vs` >>
  simp[FitsVals_def, piCtx_def, consList_def, appList_def, FOLDL_APPEND] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then
    [`\r. SetLib_piV L (interp L M phi r h) (\x. G (cons x r))`, `f`, `t`] mp_tac) >>
  simp[appList_def] >> disch_tac >>
  qspecl_then [`L`, `interp L M phi (consList t rho) h`,
    `FOLDL L.app f (REVERSE t)`, `h'`, `\x. G (cons x (consList t rho))`]
    mp_tac SetLib_app_mem_piV >> simp[]
QED

(* Lean: Fragment.appList_lamCtx  Ctx.lean:282 *)
Theorem appList_lamCtx:
  SetLib L ==> !M phi rho Gamma FF vs.
  FitsVals L M phi rho Gamma vs ==>
  appList L (lamCtx L M phi rho Gamma FF) (REVERSE vs) = FF (consList vs rho)
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma` >> rpt gen_tac >> Cases_on `vs` >>
  simp[FitsVals_def, consList_def, lamCtx_def, appList_def, FOLDL_APPEND] >>
  strip_tac >> first_x_assum (qspecl_then
    [`\r. SetLib_lamV L (interp L M phi r h) (\x. FF (cons x r))`, `t`] mp_tac) >>
  simp[appList_def] >> disch_then (fn th => simp[th, SetLib_app_lamV])
QED

(* Lean: Fragment.lamCtx_eq_pt  Ctx.lean:301 *)
Theorem lamCtx_eq_pt:
  SetLib L ==> !M phi rho Gamma FF.
  (!vs. FitsVals L M phi rho Gamma vs ==> FF (consList vs rho) = L.pt) ==>
  lamCtx L M phi rho Gamma FF = L.pt
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[lamCtx_def, FitsVals_def, consList_def])
  >> rw[lamCtx_def] >> first_x_assum irule >> BETA_TAC >>
  rpt strip_tac >> irule SetLib_lamV_eq_pt >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_def]
QED

Triviality ctx_univ_from_zero:
  SetLib L /\ L.Mem x (L.univv 0) ==> L.Mem x (L.univv n)
Proof
  simp[SetLib_def] >> strip_tac >>
  qpat_x_assum `!m n x. m <= n ==> _` (qspecl_then [`0`, `n`, `x`] mp_tac) >>
  simp[]
QED

Triviality ctx_piV_mem_univ:
  !L n A B. SetLib L /\ n <> 0 /\ L.Mem A (L.univv n) /\
  (!x. L.Mem x A ==> L.Mem (B x) (L.univv n)) ==>
  L.Mem (SetLib_piV L A B) (L.univv n)
Proof
  rpt gen_tac >> strip_tac >> simp[SetLib_piV_def] >> Cases_on `SetLib_propB L A B`
  >- (simp[] >> irule ctx_univ_from_zero >> simp[SetLib_piR_true_mem_univ_zero])
  >> simp[SetLib_piR_false_mem_univ]
QED

(* Lean: Fragment.piCtx_mem_univ  Ctx.lean:313 *)
Theorem piCtx_mem_univ:
  SetLib L ==> !M phi rho Gamma G n. n <> 0 ==>
  (!i A. oEL i Gamma = SOME A ==> !vs. FitsVals L M phi rho (DROP (i + 1) Gamma) vs ==>
    L.Mem (interp L M phi (consList vs rho) A) (L.univv n)) ==>
  (!vs. FitsVals L M phi rho Gamma vs ==> L.Mem (G (consList vs rho)) (L.univv n)) ==>
  L.Mem (piCtx L M phi rho Gamma G) (L.univv n)
Proof
  strip_tac >> ntac 3 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
      simp[piCtx_def, FitsVals_def, consList_def])
  >> rw[piCtx_def] >> first_x_assum irule >> simp[] >> conj_tac >>
  TRY (qmatch_goalsub_abbrev_tac `oEL _ Gamma = SOME _` >>
       rpt strip_tac >> qpat_x_assum `!i A. _` (qspecl_then [`i + 1`, `A`] mp_tac) >>
       simp[oEL_def, DROP_def] >> strip_tac)
  >> rpt strip_tac >>
  `L.Mem (interp L M phi (consList vs rho) h) (L.univv n)` by
    (qpat_x_assum `!i A. _` (qspecl_then [`0`, `h`] mp_tac) >>
     simp[oEL_def, DROP_def] >> strip_tac) >>
  qspecl_then [`L`,`n`,`interp L M phi (consList vs rho) h`,
    `\x. G (cons x (consList vs rho))`]
    (fn th => irule th) ctx_piV_mem_univ >>
  simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_def]
QED

Triviality fits_cons_all:
  (!ws. FitsVals L M phi rho (A::Gamma) ws ==> P ws) <=>
  (!vs x. FitsVals L M phi rho Gamma vs ==>
    L.Mem x (interp L M phi (consList vs rho) A) ==> P (x::vs))
Proof
  eq_tac >> strip_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def])
  >> gen_tac >> Cases_on `ws` >> simp[FitsVals_def] >> metis_tac[]
QED

(* Lean: Fragment.WellDenoted_mkPis  Ctx.lean:334 *)
Theorem WellDenoted_mkPis:
  SetLib L ==> !M phi Gamma b rho.
  (WellDenoted L M phi rho (Expr_mkPis Gamma b) <=>
    CtxWD L M phi rho Gamma /\ !vs. FitsVals L M phi rho Gamma vs ==>
      WellDenoted L M phi (consList vs rho) b /\
      (Gamma <> [] ==> SetLib_IsTy L (interp L M phi (consList vs rho) b)))
Proof
  strip_tac >> ntac 2 gen_tac >> Induct_on `Gamma`
  >- (simp[Expr_mkPis_def, CtxWD_def] >> rpt gen_tac >> eq_tac >> strip_tac
      >- (Cases_on `vs` >> simp[FitsVals_def, consList_def])
      >> first_x_assum (qspec_then `[]` mp_tac) >> simp[FitsVals_def, consList_def])
  >> simp[Expr_mkPis_def, CtxWD_def, WellDenoted_pi, interp_pi, SetLib_IsTy_piV,
          fits_cons_all, consList_def] >> metis_tac[]
QED

(* Lean: Fragment.body_ne_pt_of_mkPis  Ctx.lean:379 *)
Theorem body_ne_pt_of_mkPis:
  SetLib L ==> !M phi Gamma b rho.
  WellDenoted L M phi rho (Expr_mkPis Gamma b) ==>
  SetLib_IsTy L (interp L M phi rho (Expr_mkPis Gamma b)) ==>
  !vs. FitsVals L M phi rho Gamma vs ==> interp L M phi (consList vs rho) b <> L.pt
Proof
  strip_tac >> ntac 2 gen_tac >> Cases_on `Gamma`
  >- (simp[Expr_mkPis_def] >> rpt gen_tac >> rpt disch_tac >> gen_tac >>
      Cases_on `vs` >> simp[FitsVals_def, consList_def, SetLib_IsTy_ne_pt])
  >> simp[WellDenoted_mkPis] >> rpt strip_tac >> metis_tac[SetLib_IsTy_ne_pt]
QED

(* Lean: Fragment.IsTy_interp_mkPis  Ctx.lean:393 *)
Theorem IsTy_interp_mkPis:
  SetLib L ==> !M phi Gamma b rho.
  (Gamma = [] ==> SetLib_IsTy L (interp L M phi rho b)) ==>
  SetLib_IsTy L (interp L M phi rho (Expr_mkPis Gamma b))
Proof
  strip_tac >> ntac 2 gen_tac >> Induct_on `Gamma`
  >- simp[Expr_mkPis_def]
  >> rpt gen_tac >> Cases_on `Gamma` >>
  fs[Expr_mkPis_def, interp_pi, SetLib_IsTy_piV]
QED

(* Lean: Fragment.mkLams_ok  Ctx.lean:406 *)
Theorem mkLams_ok:
  SetLib L ==> !M phi Gamma b TT rho.
  WellDenoted L M phi rho (Expr_mkPis Gamma TT) ==>
  (!vs. FitsVals L M phi rho Gamma vs ==>
    WellDenoted L M phi (consList vs rho) b /\
    L.Mem (interp L M phi (consList vs rho) b) (interp L M phi (consList vs rho) TT)) ==>
  WellDenoted L M phi rho (Expr_mkLams Gamma b) /\
  L.Mem (interp L M phi rho (Expr_mkLams Gamma b)) (interp L M phi rho (Expr_mkPis Gamma TT))
Proof
  strip_tac >> ntac 2 gen_tac >> Induct_on `Gamma`
  >- (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
      fs[Expr_mkPis_def, Expr_mkLams_def, FitsVals_def, consList_def])
  >> rpt gen_tac >> disch_tac >> disch_tac >>
  `CtxWD L M phi rho (h::Gamma) /\
    !vs. FitsVals L M phi rho (h::Gamma) vs ==>
      WellDenoted L M phi (consList vs rho) TT /\
      SetLib_IsTy L (interp L M phi (consList vs rho) TT)` by
    (qpat_x_assum `WellDenoted _ _ _ _ (Expr_mkPis _ _)` mp_tac >>
     simp[WellDenoted_mkPis]) >>
  fs[Expr_mkPis_def, Expr_mkLams_def, CtxWD_def] >>
  first_x_assum (qspecl_then [`Expr_lam h b`, `Expr_pi h TT`, `rho`] mp_tac) >>
  simp[] >> disch_then irule >> rpt strip_tac
  >- (simp[WellDenoted_lam] >>
      qpat_x_assum `!vs. FitsVals L M phi rho Gamma vs ==> _`
        (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >> simp[] >>
      rpt strip_tac >> qpat_x_assum `!vs. FitsVals L M phi rho (h::Gamma) vs ==> WellDenoted _ _ _ _ b /\ _`
        (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def, consList_def])
  >> simp[interp_lam, interp_pi] >> irule SetLib_lamV_mem >> simp[] >>
  conj_tac >> rpt strip_tac >>
  `FitsVals L M phi rho (h::Gamma) (x::vs)` by simp[FitsVals_def] >>
  qpat_assum `!vs. _ ==> WellDenoted _ _ _ _ b /\ _`
    (qspec_then `x::vs` assume_tac) >>
  qpat_assum `!vs. _ ==> WellDenoted _ _ _ _ TT /\ _`
    (qspec_then `x::vs` assume_tac) >>
  fs[consList_def] >> metis_tac[]
QED
