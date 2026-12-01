Theory Frag_Tele_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_EnvModel_1 Frag_Tele_1

(* Lean: Fragment.Expr.instChain_const  Tele.lean:173 *)
Theorem Expr_instChain_const:
  !c ls args. Expr_instChain (Expr_const c ls) args = Expr_const c ls
Proof
  Induct_on `args` >> simp[Expr_instChain_def, Expr_inst_const]
QED

(* Lean: Fragment.Expr.instChain_mkAppN  Tele.lean:179 *)
Theorem Expr_instChain_mkAppN:
  !f args xs.
    Expr_instChain (Expr_mkAppN f args) xs =
    Expr_mkAppN (Expr_instChain f xs) (MAP (\x. Expr_instChain x xs) args)
Proof
  Induct_on `xs` >> simp[Expr_instChain_def, Expr_mkAppN_inst, MAP_MAP_o, o_DEF]
QED

(* Lean: Fragment.interp_instChain  Tele.lean:187 *)
Theorem interp_instChain:
  !L. SetLib L ==> !M phi rho args e.
    interp L M phi rho (Expr_instChain e args) =
    interp L M phi (consList (REVERSE (MAP (interp L M phi rho) args)) rho) e
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `args` >>
  simp[Expr_instChain_def, consList_def] >> rpt gen_tac >>
  simp[interp_inst, REVERSE_DEF, consList_append, consList_def] >>
  `shiftE (LENGTH args) 0 (consList (REVERSE (MAP (interp L M phi rho) args)) rho) = rho` by
    (mp_tac (Q.SPECL [`REVERSE (MAP (interp L M phi rho) args)`, `rho`] shiftE_consList) >> simp[]) >>
  `!x. instE (LENGTH args) x (consList (REVERSE (MAP (interp L M phi rho) args)) rho) =
        consList (REVERSE (MAP (interp L M phi rho) args)) (cons x rho)` by
    (gen_tac >> mp_tac (Q.SPECL [`REVERSE (MAP (interp L M phi rho) args)`, `x`, `rho`] instE_consList) >> simp[]) >>
  simp[]
QED

(* Lean: Fragment.piBodyV_env  Tele.lean:202 *)
Theorem piBodyV_env:
  !rho rho' TT B vs.
    piBodyV rho TT vs = SOME (B, rho') ==> rho' = consList (REVERSE vs) rho
Proof
  Induct_on `vs` >- simp[piBodyV_def, consList_def] >>
  rpt gen_tac >> Cases_on `TT` >>
  simp[piBodyV_def, REVERSE_DEF, consList_append, consList_def] >> metis_tac[]
QED

(* Lean: Fragment.piBodyV_inst  Tele.lean:215 *)
Theorem piBodyV_inst:
  !L. SetLib L ==> !M phi a vs e k rho B' rho'.
    piBodyV (instE k (interp L M phi (shiftE k 0 rho) a) rho) e vs = SOME (B', rho') ==>
    ?rho''. piBodyV rho (Expr_inst e a k) vs = SOME (Expr_inst B' a (k + LENGTH vs), rho'')
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `vs`
  >- (simp[piBodyV_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `e` >> simp[piBodyV_def, Expr_inst_pi] >>
  disch_tac >>
  `k + SUC (LENGTH vs) = k + 1 + LENGTH vs` by decide_tac >>
  first_x_assum (qspecl_then [`E0`, `k + 1`, `cons h rho`, `B'`, `rho'`] mp_tac) >>
  simp[shiftE_succ_cons, GSYM cons_instE] >> metis_tac[]
QED

(* Lean: Fragment.piResidual_of_piBodyV  Tele.lean:241 *)
Theorem piResidual_of_piBodyV:
  !L. SetLib L ==> !M phi rho args TT R B rho'.
    Expr_piResidual TT args = SOME R ==>
    piBodyV rho TT (MAP (interp L M phi rho) args) = SOME (B, rho') ==>
    R = Expr_instChain B args
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct_on `args`
  >- simp[Expr_piResidual_def, piBodyV_def, Expr_instChain_def] >>
  rpt gen_tac >> Cases_on `TT` >> simp[Expr_piResidual_def, piBodyV_def, Expr_instChain_def] >>
  strip_tac >> strip_tac >>
  drule_then (qspecl_then [`M`, `phi`, `h`, `MAP (interp L M phi rho) args`,
                            `E0`, `0`, `rho`, `B`, `rho'`] mp_tac) piBodyV_inst >>
  simp[shiftE_zero_zero, instE_zero] >> strip_tac >>
  first_x_assum (qspecl_then [`rho`, `Expr_inst E0 h 0`, `R`,
                               `Expr_inst B h (LENGTH args)`, `rho''`] mp_tac) >> simp[]
QED

(* Lean: Fragment.teleFitV_inst  Tele.lean:270 *)
Theorem teleFitV_inst:
  !L. SetLib L ==> !M phi a vs e k rho.
    Expr_hasPis e (LENGTH vs) ==>
    (TeleFitV L M phi rho (Expr_inst e a k) vs <=>
     TeleFitV L M phi (instE k (interp L M phi (shiftE k 0 rho) a) rho) e vs)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `vs`
  >- simp[TeleFitV_def] >>
  rpt gen_tac >> Cases_on `e` >> simp[Expr_hasPis_def, Expr_inst_pi, TeleFitV_def, interp_inst] >>
  strip_tac >> first_x_assum (qspecl_then [`E0`, `k + 1`, `cons h rho`] mp_tac) >>
  simp[shiftE_succ_cons, GSYM cons_instE]
QED

(* Lean: Fragment.teleFitV_of_teleFit  Tele.lean:290 *)
Theorem teleFitV_of_teleFit:
  !L. SetLib L ==> !M phi rho args TT.
    Expr_hasPis TT (LENGTH args) ==>
    TeleFit L M phi rho TT args ==>
    TeleFitV L M phi rho TT (MAP (interp L M phi rho) args)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `args`
  >- simp[TeleFitV_def] >>
  gen_tac >> Cases_on `TT` >> simp[Expr_hasPis_def, TeleFit_def, TeleFitV_def] >>
  strip_tac >> strip_tac >> asm_rewrite_tac[] >>
  `Expr_hasPis (Expr_inst E0 h 0) (LENGTH args)` by metis_tac[Expr_hasPis_inst] >>
  `TeleFitV L M phi rho (Expr_inst E0 h 0) (MAP (interp L M phi rho) args)` by metis_tac[] >>
  drule_then (qspecl_then [`M`, `phi`, `h`, `MAP (interp L M phi rho) args`,
                            `E0`, `0`, `rho`] mp_tac) teleFitV_inst >>
  simp[shiftE_zero_zero, instE_zero]
QED

(* Lean: Fragment.WellDenoted_mkAppN  Tele.lean:311 *)
Theorem WellDenoted_mkAppN:
  !L. SetLib L ==> !M phi rho f args.
    WellDenoted L M phi rho (Expr_mkAppN f args) ==>
    WellDenoted L M phi rho f /\ (!a. MEM a args ==> WellDenoted L M phi rho a)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `args`
  >- simp[Expr_mkAppN_def] >>
  ntac 2 gen_tac >> rewrite_tac[Expr_mkAppN_cons] >> disch_tac >>
  first_x_assum (qspec_then `Expr_app f h` mp_tac) >>
  simp[WellDenoted_app] >> metis_tac[MEM]
QED

(* Lean: Fragment.WellDenoted_mkAppN_of_spineOk  Tele.lean:327 *)
Theorem WellDenoted_mkAppN_of_spineOk:
  !L. SetLib L ==> !M phi rho f args.
    WellDenoted L M phi rho f ==>
    (!a. MEM a args ==> WellDenoted L M phi rho a) ==>
    SpineOk L (interp L M phi rho f) (MAP (interp L M phi rho) args) ==>
    WellDenoted L M phi rho (Expr_mkAppN f args)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `args`
  >- simp[Expr_mkAppN_def] >>
  ntac 2 gen_tac >> simp[Expr_mkAppN_cons, SpineOk_def] >>
  strip_tac >> strip_tac >> strip_tac >>
  first_x_assum (qspec_then `Expr_app f h` irule) >>
  simp[WellDenoted_app, interp_app] >> metis_tac[]
QED

(* Lean: Fragment.spineOk_of_teleFitV  Tele.lean:340 *)
Theorem spineOk_of_teleFitV:
  !L. SetLib L ==> !M phi vs TT rho f.
    WellDenoted L M phi rho TT ==>
    L.Mem f (interp L M phi rho TT) ==>
    TeleFitV L M phi rho TT vs ==>
    SpineOk L f vs
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct_on `vs`
  >- simp[SpineOk_def] >>
  rpt gen_tac >> Cases_on `TT` >>
  simp[TeleFitV_def, SpineOk_def, WellDenoted_pi, interp_pi] >>
  rpt strip_tac
  >- (fs[SetLib_piV_def] >> metis_tac[SetLib_appliesTo_of_mem_piR]) >>
  `L.Mem (L.app f h) (interp L M phi (cons h rho) E0)` by
    (qspecl_then [`L`, `interp L M phi rho E`, `f`, `h`,
                   `\x. interp L M phi (cons x rho) E0`] mp_tac SetLib_app_mem_piV >> simp[]) >>
  first_x_assum (qspecl_then [`E0`, `cons h rho`, `L.app f h`] mp_tac) >> metis_tac[]
QED

(* Lean: Fragment.mem_piBodyV  Tele.lean:360 *)
Theorem mem_piBodyV:
  !L. SetLib L ==> !M phi vs TT B rho rho' f.
    L.Mem f (interp L M phi rho TT) ==>
    TeleFitV L M phi rho TT vs ==>
    piBodyV rho TT vs = SOME (B, rho') ==>
    L.Mem (appList L f vs) (interp L M phi rho' B)
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct_on `vs`
  >- (simp[piBodyV_def, appList_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `TT` >> simp[TeleFitV_def, piBodyV_def, appList_cons, interp_pi] >>
  rpt strip_tac >>
  `L.Mem (L.app f h) (interp L M phi (cons h rho) E0)` by
    (qspecl_then [`L`, `interp L M phi rho E`, `f`, `h`,
                   `\x. interp L M phi (cons x rho) E0`] mp_tac SetLib_app_mem_piV >> simp[]) >>
  first_x_assum (qspecl_then [`E0`, `B`, `cons h rho`, `rho'`, `L.app f h`] mp_tac) >> simp[]
QED

(* Lean: Fragment.WellDenoted_piBodyV  Tele.lean:381 *)
Theorem WellDenoted_piBodyV:
  !L. SetLib L ==> !M phi vs TT B rho rho'.
    WellDenoted L M phi rho TT ==>
    TeleFitV L M phi rho TT vs ==>
    piBodyV rho TT vs = SOME (B, rho') ==>
    WellDenoted L M phi rho' B
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct_on `vs`
  >- (simp[piBodyV_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `TT` >> simp[TeleFitV_def, piBodyV_def, WellDenoted_pi] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`E0`, `B`, `cons h rho`, `rho'`] mp_tac) >> metis_tac[]
QED
