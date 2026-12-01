Theory Frag_Sound_9
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8

Theorem iota_strict_const_type[local]:
  SetLib L /\ EnvModel L env M /\ Env_findQ env c = SOME ci /\
  LENGTH us = LENGTH ci.lparams ==>
  WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
  L.Mem (interp L M phi rho (Expr_const c us))
    (interp L M phi rho (Expr_instL ci.lparams us ci.type))
Proof
  simp[interp_const, EnvModel_def] >> metis_tac[]
QED

Theorem iota_strict_fit[local]:
  SetLib L /\ EnvModel L env M /\ LENGTH args = majorIdx + 1 /\
  Env_findQ env c = SOME ci /\ LENGTH us = LENGTH ci.lparams /\
  Expr_hasPis ci.type (majorIdx + 1) /\
  Env_findQ env cj = SOME cij /\ LENGTH usj = LENGTH cij.lparams /\
  Expr_hasPis cij.type (LENGTH margs) /\
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) =
    SOME (Expr_pi dM bM) /\
  RedSem L env M phi Gamma (List_getD args majorIdx (Expr_bvar 0))
    (Expr_mkAppN (Expr_const cj usj) margs) /\
  Sat L M phi Gamma rho /\
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) /\
  interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt /\
  SetLib_Strict L (interp L M phi rho dM) ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const cj usj) margs) /\
  TeleFit L M phi rho (Expr_instL ci.lparams us ci.type)
    (TAKE majorIdx args ++ [Expr_mkAppN (Expr_const cj usj) margs]) /\
  TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs
Proof
  strip_tac >>
  `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
   L.Mem (interp L M phi rho (Expr_const c us))
      (interp L M phi rho (Expr_instL ci.lparams us ci.type))` by
    (irule iota_strict_const_type >> metis_tac[]) >>
  `TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) args` by
    (irule teleFit_of_ne_pt >> asm_simp_tac (srw_ss()) [Expr_hasPis_instL] >>
     conj_tac >- (qexists_tac `env` >> first_assum ACCEPT_TAC) >>
     qexists_tac `Expr_const c us` >> asm_rewrite_tac []) >>
  `args = TAKE majorIdx args ++ [List_getD args majorIdx (Expr_bvar 0)]` by
    simp[Once List_take_append_getD] >>
  `L.Mem (interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)))
         (interp L M phi rho dM)` by
    (irule Red_teleFit_snoc_mem >> simp[] >>
     conj_tac >- (qexists_tac `env` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`bM`, `Expr_instL ci.lparams us ci.type`, `TAKE majorIdx args`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `args = _` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) <> L.pt` by
    metis_tac[SetLib_ne_pt_of_mem_strict] >>
  `Expr_mkAppN (Expr_const c us) args =
      Expr_app (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))
        (List_getD args majorIdx (Expr_bvar 0))` by
    (qpat_x_assum `args = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     PURE_REWRITE_TAC [Expr_mkAppN_append] >> simp[Once Expr_mkAppN_def]) >>
  qpat_x_assum `args = _` (K ALL_TAC) >>
  `WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args)) /\
   WellDenoted L M phi rho (List_getD args majorIdx (Expr_bvar 0))` by
    metis_tac[WellDenoted_app] >>
  `interp L M phi rho (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args)) <> L.pt` by
    metis_tac[fn_ne_pt] >>
  qpat_x_assum `EnvModel L env M` (fn em =>
    assume_tac em >>
    qpat_x_assum `RedSem _ _ _ _ _ _ _`
      (qspec_then `rho` mp_tac o (fn th => MP (REWRITE_RULE [RedSem_def] th) em))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (irule teleFit_snoc >> simp[] >>
      conj_tac >- (qexists_tac `env` >> first_assum ACCEPT_TAC) >>
      conj_tac >- metis_tac[] >>
      irule teleFit_of_ne_pt >>
      `LENGTH (TAKE majorIdx args) = majorIdx` by simp[LENGTH_TAKE_EQ] >>
      `Expr_hasPis ci.type majorIdx` by metis_tac[Expr_hasPis_of_succ] >>
      asm_simp_tac (srw_ss()) [Expr_hasPis_instL] >>
      conj_tac >- (qexists_tac `env` >> first_assum ACCEPT_TAC) >>
      qexists_tac `Expr_const c us` >> asm_rewrite_tac []) >>
  `WellDenoted L M phi rho (Expr_instL cij.lparams usj cij.type) /\
   L.Mem (interp L M phi rho (Expr_const cj usj))
      (interp L M phi rho (Expr_instL cij.lparams usj cij.type))` by
    (irule iota_strict_const_type >> metis_tac[]) >>
  irule teleFit_of_ne_pt >> asm_simp_tac (srw_ss()) [Expr_hasPis_instL] >>
  conj_tac >- (qexists_tac `env` >> first_assum ACCEPT_TAC) >>
  qexists_tac `Expr_const cj usj` >> metis_tac[]
QED

(* Lean: Fragment.Red.iota_core_strict  Sound.lean:1280 *)
Theorem Red_iota_core_strict:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args major cj usj cij margs rhs dM bM nP numBefore majorIdx residual II lsI rps ridx.
  numBefore <= majorIdx ==>
  Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  LENGTH args = majorIdx + 1 ==>
  Expr_hasPis ci.type (majorIdx + 1) ==>
  RedSem L env M phi Gamma (List_getD args majorIdx (Expr_bvar 0)) major ==>
  major = Expr_mkAppN (Expr_const cj usj) margs ==>
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  Expr_hasPis cij.type (LENGTH margs) ==>
  Expr_piResidual (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args) = SOME (Expr_pi dM bM) ==>
  (!rho.
    Sat L M phi Gamma rho ==>
    WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
    interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
    SetLib_Strict L (interp L M phi rho dM)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = nP ==>
  (!p.
    MEM p (ZIP (ridx, DROP numBefore (TAKE majorIdx args))) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  (!rho.
    Sat L M phi Gamma rho ==>
    (!a.
      MEM a args ==>
      WellDenoted L M phi rho a) ==>
    (!a.
      MEM a margs ==>
      WellDenoted L M phi rho a) ==>
    TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type) (MAP (interp L M phi rho) (TAKE majorIdx args) ++ [appList
      L (M cj (MAP (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)]) ==>
    TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type) (MAP (interp L M phi rho) margs) ==>
    (!BB rho' II2 lsI2 rps2 ridx2.
      piBodyV rho (Expr_instL cij.lparams usj cij.type) (MAP (interp L M phi rho) margs) = SOME (BB, rho') ==>
      BB = Expr_mkAppN (Expr_const II2 lsI2) (rps2 ++ ridx2) ==>
      LENGTH rps2 = nP ==>
      !p.
      MEM p (ZIP (MAP (interp L M phi rho') ridx2, DROP numBefore (MAP (interp L M phi rho) (TAKE majorIdx args))))
        ==>
      FST p <> L.pt ==>
      SND p <> L.pt ==>
      FST p = SND p) ==>
    appList L (M c (MAP (Level_eval phi) us)) (MAP (interp L M phi rho) (TAKE majorIdx args) ++ [appList L (M cj (MAP
      (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)]) <> L.pt ==>
    appList L (M c (MAP (Level_eval phi) us)) (MAP (interp L M phi rho) (TAKE majorIdx args) ++ [appList L (M cj (MAP
      (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)]) = appList L (interp L M phi rho rhs) (TAKE numBefore
      (MAP (interp L M phi rho) (TAKE majorIdx args)) ++ DROP nP (MAP (interp L M phi rho) margs)) /\
    WellDenoted L M phi rho rhs /\
    SpineOk L (interp L M phi rho rhs) (TAKE numBefore (MAP (interp L M phi rho) (TAKE majorIdx args)) ++ DROP nP (MAP
      (interp L M phi rho) margs))) ==>
  RedSem L env M phi Gamma (Expr_mkAppN (Expr_const c us) args) (Expr_mkAppN rhs (TAKE numBefore args ++ DROP nP
    margs))
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `SetLib L` (fn sl =>
    qpat_x_assum `EnvModel L env M` (fn em =>
      assume_tac sl >> assume_tac em >>
      Q.SUBGOAL_THEN
        `!rho. Sat L M phi Gamma rho ==>
          WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
          interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
          WellDenoted L M phi rho major /\
          TeleFit L M phi rho (Expr_instL ci.lparams us ci.type)
            (TAKE majorIdx args ++ [major]) /\
          TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs`
        (fn cert =>
          let
            val core = MATCH_MP
                (Q.SPECL [`env`, `M`] (MATCH_MP Red_iota_core_sem sl)) em
            val core = Q.SPECL [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`,
                                `cj`, `usj`, `cij`, `margs`, `rhs`, `nP`, `numBefore`,
                                `majorIdx`, `residual`, `II`, `lsI`, `rps`, `ridx`] core
            fun apply th =
              if boolSyntax.is_imp (concl th) then
                FIRST_ASSUM (fn h => apply (MP th h))
              else ACCEPT_TAC th
          in assume_tac cert >> apply core end))) >>
  gen_tac >> ntac 3 disch_tac >>
  qpat_x_assum `major = _` SUBST_ALL_TAC >>
  irule iota_strict_fit >> asm_rewrite_tac [] >>
  conj_tac
  >- (qexistsl_tac [`bM`, `dM`] >> simp[] >>
      qpat_x_assum `!r. _ ==> _ ==> _ ==> SetLib_Strict _ _`
        (qspec_then `rho` mp_tac) >> asm_rewrite_tac []) >>
  qexistsl_tac [`Gamma`, `c`, `env`] >> asm_rewrite_tac []
QED
