Theory Frag_Sound_6
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5

Theorem iota_type_ok:
  EnvModel L env M /\ Env_findQ env c = SOME ci /\
  LENGTH us = LENGTH ci.lparams ==>
  WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
  L.Mem (M c (MAP (Level_eval phi) us))
    (interp L M phi rho (Expr_instL ci.lparams us ci.type))
Proof
  strip_tac >>
  qpat_x_assum `EnvModel L env M`
    (qspecl_then [`c`, `ci`] mp_tac o CONJUNCT1 o REWRITE_RULE [EnvModel_def]) >>
  simp[] >> disch_then (qspecl_then [`phi`, `rho`, `us`] mp_tac) >> simp[]
QED

(* Lean: Fragment.Red.iota_core_sem  Sound.lean:1028 *)
Theorem Red_iota_core_sem:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args major cj usj cij margs rhs nP numBefore majorIdx residual II lsI rps ridx.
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
  (!rho.
    Sat L M phi Gamma rho ==>
    WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
    interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
    WellDenoted L M phi rho major /\
    TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args ++ [major]) /\
    TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs) ==>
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
  rpt (gen_tac ORELSE disch_tac) >>
  simp[RedSem_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `major = _` SUBST_ALL_TAC >>
  `!a. MEM a args ==> WellDenoted L M phi rho a` by
    (drule_then (qspecl_then [`M`, `phi`, `rho`, `Expr_const c us`, `args`] mp_tac)
       WellDenoted_mkAppN >> simp[]) >>
  qpat_x_assum `!rr. Sat L M phi Gamma rr ==> WellDenoted _ _ _ _ _ ==> _`
    (qspec_then `rho` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  `!a. MEM a margs ==> WellDenoted L M phi rho a` by
    (drule_then (qspecl_then [`M`, `phi`, `rho`, `Expr_const cj usj`, `margs`] mp_tac)
       WellDenoted_mkAppN >> simp[]) >>
  `args = TAKE majorIdx args ++ [List_getD args majorIdx (Expr_bvar 0)]` by
    (match_mp_tac List_take_append_getD >> first_assum ACCEPT_TAC) >>
  `Expr_mkAppN (Expr_const c us) args =
   Expr_app (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))
     (List_getD args majorIdx (Expr_bvar 0))` by
    (qpat_x_assum `args = TAKE majorIdx args ++ [_]`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
     simp[Once Expr_mkAppN_append] >> simp[Expr_mkAppN_def]) >>
  `LENGTH (TAKE majorIdx args) = majorIdx` by simp[LENGTH_TAKE] >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
      (MAP (interp L M phi rho)
        (TAKE majorIdx args ++ [Expr_mkAppN (Expr_const cj usj) margs]))` by
    (irule teleFitV_of_teleFit >> simp[Expr_hasPis_instL]) >>
  `TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type)
      (MAP (interp L M phi rho) margs)` by
    (irule teleFitV_of_teleFit >> simp[Expr_hasPis_instL]) >>
  `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
   L.Mem (M c (MAP (Level_eval phi) us))
     (interp L M phi rho (Expr_instL ci.lparams us ci.type))` by
    (match_mp_tac iota_type_ok >> metis_tac[]) >>
  `interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) =
   interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs)` by
    (drule_then (drule_then (qspecl_then
       [`phi`, `Gamma`, `rho`, `Expr_instL ci.lparams us ci.type`, `Expr_const c us`,
        `List_getD args majorIdx (Expr_bvar 0)`, `Expr_mkAppN (Expr_const cj usj) margs`,
        `TAKE majorIdx args`] mp_tac)) major_eq >>
     qpat_x_assum `Expr_mkAppN (Expr_const c us) args = _`
       (fn th => rewrite_tac [GSYM th]) >>
     simp[interp_const]) >>
  `interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs) =
   appList L (M cj (MAP (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)` by
    simp[interp_mkAppN_appList, interp_const] >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (MAP (interp L M phi rho) (TAKE majorIdx args) ++
       [appList L (M cj (MAP (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)])` by
    (qpat_x_assum `TeleFitV _ _ _ _ (Expr_instL ci.lparams us ci.type) _` mp_tac >>
     asm_simp_tac bool_ss [MAP_APPEND, MAP]) >>
  `!a. MEM a ridx ==> WellDenoted L M phi rho a` by
    (`WellDenoted L M phi rho (Expr_instL cij.lparams usj cij.type)` by
       metis_tac[iota_type_ok] >>
     `WellDenoted L M phi rho residual` by
       (drule_then (drule_then (qspecl_then
          [`phi`, `rho`, `Expr_instL cij.lparams usj cij.type`, `margs`, `residual`] mp_tac))
          WellDenoted_piResidual >> simp[]) >>
     drule_then (qspecl_then [`M`, `phi`, `rho`, `Expr_const II lsI`, `rps ++ ridx`] mp_tac)
       WellDenoted_mkAppN >> simp[MEM_APPEND] >> metis_tac[]) >>
  (* Compare the indices in the body environment via their instantiated residuals. *)
  `!BB rho' II2 lsI2 rps2 ridx2.
      piBodyV rho (Expr_instL cij.lparams usj cij.type)
        (MAP (interp L M phi rho) margs) = SOME (BB, rho') ==>
      BB = Expr_mkAppN (Expr_const II2 lsI2) (rps2 ++ ridx2) ==>
      LENGTH rps2 = nP ==>
      !p. MEM p (ZIP (MAP (interp L M phi rho') ridx2,
                  DROP numBefore (MAP (interp L M phi rho) (TAKE majorIdx args)))) ==>
           FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `residual = Expr_instChain BB margs` by
       (drule_then (qspecl_then
          [`M`, `phi`, `rho`, `margs`, `Expr_instL cij.lparams usj cij.type`, `residual`, `BB`, `rho'`] mp_tac)
          piResidual_of_piBodyV >> simp[]) >>
     `rps ++ ridx = MAP (\x. Expr_instChain x margs) rps2 ++
                    MAP (\x. Expr_instChain x margs) ridx2` by
       (qpat_x_assum `residual = Expr_instChain _ _` mp_tac >>
        asm_simp_tac bool_ss [Expr_instChain_mkAppN, Expr_instChain_const, MAP_APPEND] >>
        metis_tac[Expr_mkAppN_const_inj]) >>
     `ridx = MAP (\x. Expr_instChain x margs) ridx2` by
       (qpat_x_assum `rps ++ ridx = _` mp_tac >>
        simp[APPEND_11_LENGTH]) >>
     `MAP (interp L M phi rho') ridx2 = MAP (interp L M phi rho) ridx` by
       (qpat_x_assum `ridx = _` (fn th => ONCE_REWRITE_TAC [th]) >>
        drule piBodyV_env >> disch_then SUBST_ALL_TAC >>
        simp[MAP_MAP_o, combinTheory.o_DEF, interp_instChain] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC) >>
     `!b. MEM b (DROP numBefore (TAKE majorIdx args)) ==> WellDenoted L M phi rho b` by
       metis_tac[MEM_DROP_IMP, MEM_TAKE] >>
     drule_then (drule_then (qspecl_then [`phi`, `Gamma`, `rho`] mp_tac)) cmp_vals >>
     simp[] >>
     disch_then (qspecl_then [`ridx`, `DROP numBefore (TAKE majorIdx args)`] mp_tac) >>
     simp[MAP_DROP] >> disch_then (qspec_then `p` mp_tac) >>
     qpat_x_assum `MEM p (ZIP (MAP (interp L M phi rho') ridx2, _))` mp_tac >>
     simp[]) >>
  `interp L M phi rho (Expr_mkAppN (Expr_const c us) args) =
   appList L (M c (MAP (Level_eval phi) us))
     (MAP (interp L M phi rho) (TAKE majorIdx args) ++
      [appList L (M cj (MAP (Level_eval phi) usj)) (MAP (interp L M phi rho) margs)])` by
    (qpat_x_assum `args = TAKE majorIdx args ++ [_]`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th]))))) >>
     asm_simp_tac bool_ss [interp_mkAppN_appList, interp_const, MAP_APPEND, MAP]) >>
  qpat_x_assum `!rr. Sat L M phi Gamma rr ==> (!a. MEM a args ==> _) ==> _`
    (qspec_then `rho` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `MAP (interp L M phi rho) (TAKE numBefore args ++ DROP nP margs) =
    TAKE numBefore (MAP (interp L M phi rho) (TAKE majorIdx args)) ++
    DROP nP (MAP (interp L M phi rho) margs)` by
    simp[MAP_APPEND, GSYM MAP_TAKE, GSYM MAP_DROP, TAKE_TAKE_MIN, MIN_ALT] >>
  conj_tac
  >- (irule WellDenoted_mkAppN_of_spineOk >> asm_simp_tac bool_ss [] >>
      metis_tac[MEM_APPEND, MEM_TAKE, MEM_DROP_IMP]) >>
  asm_simp_tac bool_ss [interp_mkAppN_appList]
QED
