Theory Frag_Sound_11
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9 Frag_Sound_10

(* Lean: Fragment.Red.iota_core_prop  Sound.lean:1516 *)
Theorem Red_iota_core_prop:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args major cj usj cij margs rhs dM bM doms' tys' nP numBefore majorIdx residual II lsI rps ridx
    Ii u.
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
  Expr_piDomains (Expr_instL cij.lparams usj cij.type) margs = SOME doms' ==>
  LENGTH tys' = LENGTH doms' ==>
  (!p.
    MEM p (ZIP (margs, tys')) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys', doms')) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME residual ==>
  residual = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==>
  LENGTH rps = nP ==>
  Env_findQ env II = SOME Ii ==>
  LENGTH lsI = LENGTH Ii.lparams ==>
  Expr_hasPis Ii.type (LENGTH (rps ++ ridx)) ==>
  Expr_piResidual (Expr_instL Ii.lparams lsI Ii.type) (rps ++ ridx) = SOME (Expr_sort u) ==>
  (!rho.
    Sat L M phi Gamma rho ==>
    (!a.
      MEM a args ==>
      WellDenoted L M phi rho a) ==>
    SetLib_Strict L (interp L M phi rho dM) \/
    Level_eval phi u = 0) ==>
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
  rpt (gen_tac ORELSE disch_tac) >>
  mp_tac (Q.SPEC `L` Red_iota_core_slot) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then [`env`, `M`] mp_tac) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then
    [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`, `cj`, `usj`,
     `cij`, `margs`, `rhs`, `dM`, `bM`, `doms'`, `tys'`, `nP`,
     `numBefore`, `majorIdx`, `residual`, `II`, `lsI`, `rps`, `ridx`] mp_tac) >>
  rpt (impl_tac >- (FIRST_ASSUM ACCEPT_TAC)) >>
  impl_tac >- (
    rpt (gen_tac ORELSE disch_tac) >>
    `!a. MEM a args ==> WellDenoted L M phi rho a` by (
      drule_then (qspecl_then [`M`, `phi`, `rho`, `Expr_const c us`, `args`] mp_tac)
        WellDenoted_mkAppN >>
      impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
      strip_tac >> (FIRST_ASSUM ACCEPT_TAC)) >>
    qpat_x_assum `!rho. Sat L M phi Gamma rho ==> _ ==> SetLib_Strict L _ \/ _`
      (qspec_then `rho` mp_tac) >>
    impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >> impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
    disch_then (DISJ_CASES_THEN ASSUME_TAC) >- (
      `L.Mem L.pt (interp L M phi rho dM)` by (
        qpat_x_assum `L.Mem _ _` mp_tac >> simp[]) >>
      drule_then (qspecl_then [`interp L M phi rho dM`, `L.pt`] mp_tac)
        SetLib_ne_pt_of_mem_strict >>
      simp[]) >>
    mp_tac (Q.SPEC `L` ctorApp_eq_pt_of_sortZero) >>
    impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
    disch_then (qspecl_then [`env`, `M`] mp_tac) >>
    impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
    disch_then (qspecl_then
      [`phi`, `rho`, `cj`, `usj`, `cij`, `margs`, `II`, `Ii`, `lsI`,
       `rps ++ ridx`, `u`] mp_tac) >>
    `Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs =
       SOME (Expr_mkAppN (Expr_const II lsI) (rps ++ ridx))` by simp[] >>
    rpt (impl_tac >- (FIRST_ASSUM ACCEPT_TAC)) >> simp[]) >>
  rpt (impl_tac >- (FIRST_ASSUM ACCEPT_TAC)) >> simp[]
QED
