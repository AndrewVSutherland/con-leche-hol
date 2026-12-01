Theory Frag_Sound_10
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9

Theorem iota_slot_const_type:
  !L env M phi rho c ci us.
  SetLib L ==> EnvModel L env M ==> Env_findQ env c = SOME ci ==>
  LENGTH us = LENGTH ci.lparams ==>
  WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
  L.Mem (interp L M phi rho (Expr_const c us))
    (interp L M phi rho (Expr_instL ci.lparams us ci.type))
Proof
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `EnvModel L env M`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [EnvModel_def]) >>
  disch_then (qspecl_then [`c`, `ci`] mp_tac) >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`phi`, `rho`, `us`] mp_tac) >>
  simp[interp_const]
QED

(* Lean: Fragment.Red.iota_core_slot  Sound.lean:1390 *)
Theorem Red_iota_core_slot:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c us ci args major cj usj cij margs rhs dM bM doms' tys' nP numBefore majorIdx residual II lsI rps ridx.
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
  (!rho.
    Sat L M phi Gamma rho ==>
    WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
    interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
    (!a.
      MEM a margs ==>
      WellDenoted L M phi rho a) ==>
    TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs ==>
    L.Mem (interp L M phi rho (List_getD args majorIdx (Expr_bvar 0))) (interp L M phi rho dM) ==>
    interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) = L.pt ==>
    interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs) = L.pt) ==>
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
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `major = _` SUBST_ALL_TAC >>
  `!rho. Sat L M phi Gamma rho ==>
      WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
      interp L M phi rho (Expr_mkAppN (Expr_const c us) args) <> L.pt ==>
      WellDenoted L M phi rho (Expr_mkAppN (Expr_const cj usj) margs) /\
      TeleFit L M phi rho (Expr_instL ci.lparams us ci.type)
        (TAKE majorIdx args ++ [Expr_mkAppN (Expr_const cj usj) margs]) /\
      TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs` by (
    gen_tac >> rpt disch_tac >>
    `!a. MEM a args ==> WellDenoted L M phi rho a` by
      (drule_then (qspecl_then [`M`,`phi`,`rho`,`Expr_const c us`,`args`] mp_tac)
         WellDenoted_mkAppN >> asm_rewrite_tac [] >> simp[]) >>
    `WellDenoted L M phi rho (Expr_instL ci.lparams us ci.type) /\
     L.Mem (interp L M phi rho (Expr_const c us))
       (interp L M phi rho (Expr_instL ci.lparams us ci.type))` by
      (irule iota_slot_const_type >> asm_rewrite_tac [] >> qexists_tac `env` >> asm_rewrite_tac []) >>
    `TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) args` by
      (irule teleFit_of_ne_pt >> simp[Expr_hasPis_instL] >>
       conj_tac >- (qexists_tac `env` >> asm_rewrite_tac []) >>
       qexists_tac `Expr_const c us` >> asm_rewrite_tac []) >>
    `L.Mem (interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)))
      (interp L M phi rho dM)` by (
        irule Red_teleFit_snoc_mem >> asm_rewrite_tac [] >>
        conj_tac >- (qexists_tac `env` >> asm_rewrite_tac []) >>
        qexistsl_tac [`bM`,`Expr_instL ci.lparams us ci.type`,`TAKE majorIdx args`] >>
        asm_rewrite_tac [] >>
        qpat_x_assum `LENGTH (args:Expr list) = majorIdx + 1` (fn h =>
          ONCE_REWRITE_TAC [GSYM (MATCH_MP
            (ISPECL [``Expr_bvar 0``,``args:Expr list``,``majorIdx:num``] List_take_append_getD) h)]) >>
        first_assum ACCEPT_TAC) >>
    `Expr_mkAppN (Expr_const c us) args =
      Expr_app (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))
        (List_getD args majorIdx (Expr_bvar 0))` by
      (qpat_x_assum `LENGTH (args:Expr list) = majorIdx + 1` (fn h =>
         CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (MATCH_MP
           (ISPECL [``Expr_bvar 0``,``args:Expr list``,``majorIdx:num``] List_take_append_getD) h))))) >>
       simp[Once Expr_mkAppN_append, Expr_mkAppN_def]) >>
    `TeleFit L M phi rho (Expr_instL ci.lparams us ci.type) (TAKE majorIdx args)` by (
      `Expr_hasPis ci.type (LENGTH (TAKE majorIdx args))` by
        (`LENGTH (TAKE majorIdx args) = majorIdx` by simp[LENGTH_TAKE_EQ] >>
         asm_rewrite_tac [] >> irule Expr_hasPis_of_succ >> asm_rewrite_tac []) >>
      `WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args))` by
        (qpat_x_assum `WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args)` mp_tac >>
         simp[WellDenoted_app]) >>
      `interp L M phi rho (Expr_mkAppN (Expr_const c us) (TAKE majorIdx args)) <> L.pt` by
        (irule fn_ne_pt >> metis_tac[]) >>
      irule teleFit_of_ne_pt >> simp[Expr_hasPis_instL] >>
      conj_tac >- (qexists_tac `env` >> asm_rewrite_tac []) >>
      qexists_tac `Expr_const c us` >> simp[]) >>
    `!a. MEM a margs ==> WellDenoted L M phi rho a` by (
      `LENGTH margs = LENGTH tys'` by metis_tac[Expr_length_of_piDomains] >>
      gen_tac >> disch_tac >>
      drule_then (qspec_then `a` mp_tac) List_exists_mem_zip_of_length >>
      asm_rewrite_tac [] >> disch_then (qx_choose_then `t` assume_tac) >>
      qpat_x_assum `!p. MEM p (ZIP (margs,tys')) ==> _`
        (qspec_then `(a,t)` mp_tac) >> simp[InferSem_def] >>
      disch_then (qspec_then `rho` mp_tac) >> simp[]) >>
    `WellDenoted L M phi rho (Expr_instL cij.lparams usj cij.type) /\
     L.Mem (interp L M phi rho (Expr_const cj usj))
       (interp L M phi rho (Expr_instL cij.lparams usj cij.type))` by
      (irule iota_slot_const_type >> asm_rewrite_tac [] >> qexists_tac `env` >> asm_rewrite_tac []) >>
    `TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs` by
      (irule teleFit_of_certs >> asm_rewrite_tac [] >> qexistsl_tac [`Gamma`,`doms'`,`env`,`tys'`] >>
       asm_rewrite_tac []) >>
    `WellDenoted L M phi rho (Expr_mkAppN (Expr_const cj usj) margs)` by (
      irule WellDenoted_mkAppN_of_spineOk >> simp[WellDenoted_const] >>
      irule spineOk_of_teleFitV >> asm_rewrite_tac [] >> qexistsl_tac [`M`,`Expr_instL cij.lparams usj cij.type`,`phi`,`rho`] >>
      simp[] >> irule teleFitV_of_teleFit >> simp[Expr_hasPis_instL]) >>
    `WellDenoted L M phi rho (List_getD args majorIdx (Expr_bvar 0))` by (
      qpat_x_assum `!a. MEM a args ==> WellDenoted L M phi rho a` irule >>
      qpat_x_assum `LENGTH (args:Expr list) = majorIdx + 1` (fn h =>
        CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV (MATCH_MP
          (ISPECL [``Expr_bvar 0``,``args:Expr list``,``majorIdx:num``] List_take_append_getD) h))))) >>
      simp[]) >>
    `L.Mem (interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs))
      (interp L M phi rho dM)` by (
      `interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) =
       interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs)` suffices_by
        (disch_then (fn h => ONCE_REWRITE_TAC [GSYM h]) >> first_assum ACCEPT_TAC) >>
      Cases_on `interp L M phi rho (List_getD args majorIdx (Expr_bvar 0)) = L.pt`
      >- (qpat_x_assum `!rho. Sat L M phi Gamma rho ==>
            WellDenoted L M phi rho (Expr_mkAppN (Expr_const c us) args) ==>
            _ ==> _ ==> _ ==> _ ==> _ ==> _`
            (qspec_then `rho` mp_tac) >> asm_rewrite_tac [] >>
          disch_then (ACCEPT_TAC o SYM)) >>
      qpat_x_assum `RedSem _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [RedSem_def]) >>
      asm_rewrite_tac [] >> disch_then (qspec_then `rho` mp_tac) >> simp[]) >>
    asm_rewrite_tac [] >>
    irule teleFit_snoc >> asm_rewrite_tac [] >>
    conj_tac >- (qexists_tac `env` >> asm_rewrite_tac []) >>
    qexistsl_tac [`bM`,`dM`] >> asm_rewrite_tac []
  ) >>
  qpat_x_assum `SetLib L` (fn hL =>
    qpat_x_assum `EnvModel L env M` (fn hM =>
      mp_tac (Q.SPECL [`phi`,`Gamma`,`c`,`us`,`ci`,`args`,
          `Expr_mkAppN (Expr_const cj usj) margs`,`cj`,`usj`,`cij`,`margs`,
          `rhs`,`nP`,`numBefore`,`majorIdx`,`residual`,`II`,`lsI`,`rps`,`ridx`]
        (MATCH_MP (Q.SPECL [`env`,`M`] (MATCH_MP Red_iota_core_sem hL)) hM)))) >>
  asm_rewrite_tac []
QED
