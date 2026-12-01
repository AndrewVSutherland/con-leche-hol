Theory Frag_Sound_7
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6

(* Lean: Fragment.Red.iota_core  Sound.lean:1170 *)
Theorem Red_iota_core:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args major cj usj cij margs rhs dM bM tM doms' tys' nP numBefore majorIdx residual II lsI rps
    ridx.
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
  InferSem L env M phi Gamma major tM ==>
  DefEqSem L env M phi Gamma tM dM ==>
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
  rpt strip_tac >>
  qpat_assum `SetLib L` (fn hL =>
  qpat_assum `EnvModel L env M` (fn hM =>
  let
    fun model_rule th =
      MATCH_MP (MATCH_MP (ISPEC (rand (concl hL)) th) hL) hM
    fun apply_exact th =
      if is_imp (concl th) then
        let val (prem, _) = dest_imp (concl th) in
          (FIRST_ASSUM (fn h => if aconv (concl h) prem then apply_exact (MP th h) else NO_TAC)
           ORELSE SUBGOAL_THEN prem (fn h => apply_exact (MP th h)))
        end
      else ACCEPT_TAC th
  in
    qspecl_then [`phi`, `Gamma`, `c`, `us`, `ci`, `args`, `major`,
      `cj`, `usj`, `cij`, `margs`, `rhs`, `nP`, `numBefore`, `majorIdx`,
      `residual`, `II`, `lsI`, `rps`, `ridx`] apply_exact (model_rule Red_iota_core_sem) >>
    rpt gen_tac >> rpt disch_tac >>
    `!a. MEM a (TAKE majorIdx args) ==> WellDenoted L M phi rho a` by
      (rpt strip_tac >>
       imp_res_tac MEM_TAKE >>
       drule_all WellDenoted_mkAppN >> simp[]) >>
    `WellDenoted L M phi rho major /\ WellDenoted L M phi rho tM /\
       SetLib_IsTy L (interp L M phi rho tM) /\
       L.Mem (interp L M phi rho major) (interp L M phi rho tM)` by
      (qpat_x_assum `InferSem L env M phi Gamma major tM` mp_tac >>
       simp[InferSem_def]) >>
    `!a. MEM a margs ==> WellDenoted L M phi rho a` by
      (rpt strip_tac >>
       `WellDenoted L M phi rho (Expr_mkAppN (Expr_const cj usj) margs)` by
         metis_tac[] >>
       drule_all WellDenoted_mkAppN >> simp[]) >>
    `Expr_mkAppN (Expr_const c us) args =
       Expr_app (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))
         (List_getD args majorIdx (Expr_bvar 0))` by
      (qspecl_then [`Expr_bvar 0`, `args`, `majorIdx`] mp_tac List_take_append_getD >>
       asm_rewrite_tac[] >> disch_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
       simp[Expr_mkAppN_append, Expr_mkAppN_def]) >>
    `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
     L.Mem (M c (MAP (Level_eval phi) us))
       (interp L M phi rho (Expr_instL ci.lparams us ci.type))` by
      (qpat_x_assum `EnvModel L env M` mp_tac >>
       simp[EnvModel_def] >> strip_tac >>
       qpat_x_assum `!c ci. Env_findQ env c = SOME ci ==> !phi rho ls. _` (qspecl_then [`c`, `ci`] mp_tac) >>
       asm_rewrite_tac[] >> disch_then (qspecl_then [`phi`, `rho`, `us`] mp_tac) >> simp[]) >>
    `WellDenoted L M phi rho (Expr_instL cij.lparams usj cij.type)` by
      (qpat_x_assum `EnvModel L env M` mp_tac >>
       simp[EnvModel_def] >> strip_tac >>
       qpat_x_assum `!c ci. Env_findQ env c = SOME ci ==> !phi rho ls. _` (qspecl_then [`cj`, `cij`] mp_tac) >>
       asm_rewrite_tac[] >> disch_then (qspecl_then [`phi`, `rho`, `usj`] mp_tac) >> simp[]) >>
    `TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args)` by
      (qspecl_then [`phi`, `rho`, `TAKE majorIdx args`, `Expr_const c us`,
         `Expr_instL ci.lparams us ci.type`] apply_exact (model_rule teleFit_of_ne_pt) >>
       asm_rewrite_tac[] >> simp[interp_const, Expr_hasPis_instL, LENGTH_TAKE_EQ] >>
       rpt conj_tac
       >- metis_tac[Expr_hasPis_of_succ]
       >- (qpat_x_assum `WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args)` mp_tac >>
           asm_rewrite_tac[] >> simp[WellDenoted_app])
       >- (irule (model_rule fn_ne_pt) >> qexists_tac `List_getD args majorIdx (Expr_bvar 0)` >>
           qpat_x_assum `interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt` mp_tac >>
           asm_rewrite_tac[])) >>
    conj_tac >- (first_assum ACCEPT_TAC) >>
    conj_tac
    >- (qspecl_then [`phi`, `rho`, `major`, `dM`, `bM`, `Expr_instL ci.lparams us ci.type`,
          `TAKE majorIdx args`] apply_exact (model_rule teleFit_snoc) >> asm_rewrite_tac[] >>
        `WellDenoted L M phi rho (Expr_pi dM bM)` by
          (qspecl_then [`phi`, `rho`, `Expr_instL ci.lparams us ci.type`, `TAKE majorIdx args`,
             `Expr_pi dM bM`] apply_exact (model_rule WellDenoted_piResidual) >> asm_rewrite_tac[]) >>
        `WellDenoted L M phi rho dM /\ SetLib_IsTy L (interp L M phi rho dM)` by
          (qpat_x_assum `WellDenoted L M phi rho (Expr_pi dM bM)` mp_tac >> simp[WellDenoted_pi]) >>
        `interp L M phi rho tM = interp L M phi rho dM` by
          (qpat_x_assum `DefEqSem L env M phi Gamma tM dM` mp_tac >>
           simp[DefEqSem_def] >> disch_then (qspec_then `rho` irule) >>
           metis_tac[SetLib_IsTy_ne_pt]) >>
        metis_tac[]) >>
    qspecl_then [`phi`, `Gamma`, `rho`] (fn th =>
      qpat_assum `Sat L M phi Gamma rho` (fn hs =>
        qspecl_then [`Expr_instL cij.lparams usj cij.type`, `margs`, `tys'`, `doms'`] apply_exact
          (MATCH_MP th hs))) (model_rule teleFit_of_certs) >>
    asm_rewrite_tac[]
  end))
QED
