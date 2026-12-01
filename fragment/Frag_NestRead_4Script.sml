Theory Frag_NestRead_4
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
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3

Theorem nestread4_SetLib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.IndSpec.Reader.read_motiveTy1  NestRead.lean:735 *)
Theorem IndSpec_Reader_read_motiveTy1:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==> SS.nest = SOME N ==>
  !ps m rho. LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N) =
    SetLib_piV L (IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps) (\x. SetLib_typeU L (Level_eval phi' (IndSpec_ell SS)))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `interp L M' phi' (consList [m] (consList ps rho)) (IndSpec_classTy SS N 1) =
   IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps` by
    (simp[IndSpec_classAt_def] >> irule IndSpec_Reader_classTy_fit >>
     simp[] >> metis_tac[]) >>
  fs[consList_def] >>
  simp[IndSpec_motiveTy1_def, interp_mkPis, piCtx_cons, piCtx_nil, interp_def]
QED

(* Lean: Fragment.IndSpec.Reader.motive1Ok_of_mem  NestRead.lean:751 *)
Theorem IndSpec_Reader_motive1Ok_of_mem:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==> SS.nest = SOME N ==>
  !ps m m1 rho. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  L.Mem m1 (interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==>
  !tt. L.Mem tt (IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  L.Mem (appList L m1 [tt]) (SetLib_typeU L (Level_eval phi' (IndSpec_ell SS)))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N) =
   SetLib_piV L (IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps)
     (\x. SetLib_typeU L (Level_eval phi' (IndSpec_ell SS)))` by
    metis_tac[IndSpec_Reader_read_motiveTy1] >>
  fs[] >> simp[appList_def] >>
  qspecl_then [`L`, `IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps`,
    `m1`, `tt`, `\x. SetLib_typeU L (Level_eval phi' (IndSpec_ell SS))`]
    mp_tac SetLib_app_mem_piV >> simp[]
QED

Theorem nestread4_extras_length:
  LENGTH minsK = NestInfo_nK N ==> LENGTH mins = IndSpec_n SS ==>
  LENGTH (minsK ++ mins ++ [m1; m]) = IndSpec_oN SS N
Proof
  simp[IndSpec_oN_def] >> decide_tac
QED

Theorem nestread4_fits_extras:
  SetLib L ==> LENGTH minsK = NestInfo_nK N ==> LENGTH mins = IndSpec_n SS ==>
  (FitsVals L M phi rho (IndSpec_extrasN SS N ++ SS.toIndBase.params)
     (minsK ++ (mins ++ (m1 :: m :: ps))) <=>
   FitsVals L M phi rho SS.toIndBase.params ps /\
   L.Mem m (interp L M phi (consList ps rho) (IndSpec_motiveTy SS)) /\
   L.Mem m1 (interp L M phi (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\
   FitsVals L M phi (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\
   FitsVals L M phi (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK)
Proof
  strip_tac >> rpt disch_tac >>
  PURE_REWRITE_TAC[IndSpec_extrasN_def, GSYM APPEND_ASSOC, listTheory.APPEND] >>
  asm_simp_tac bool_ss [FitsVals_append, FitsVals_def, LENGTH_APPEND, LENGTH,
    IndSpec_length_minorsCtxN, IndSpec_length_minorsCtxK] >>
  PURE_REWRITE_TAC[consList_append, consList_def] >> tautLib.TAUT_TAC
QED

(* Lean: Fragment.IndSpec.Reader.fits_recCtxN_iff  NestRead.lean:768 *)
Theorem IndSpec_Reader_fits_recCtxN_iff:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==>
  !rho tt iss minsK mins m1 m ps.
  LENGTH iss = IndSpec_nI SS ==> LENGTH minsK = NestInfo_nK N ==> LENGTH mins = IndSpec_n SS ==>
  LENGTH ps = IndSpec_nP SS ==>
  (FitsVals L M' phi' rho (IndSpec_recCtxN SS N) ((tt :: iss) ++ minsK ++ mins ++ [m1; m] ++ ps) <=>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
    L.Mem m (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) /\
    L.Mem m1 (interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\
    FitsVals L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\
    FitsVals L M' phi' (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss /\
    L.Mem tt ((IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) iss))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `LENGTH (minsK ++ mins ++ [m1; m]) = IndSpec_oN SS N` by
    metis_tac[nestread4_extras_length] >>
  `FitsVals L M' phi' (consList (minsK ++ (mins ++ (m1 :: m :: ps))) rho)
     (IndSpec_indicesAt SS (IndSpec_oN SS N)) iss <=>
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss` by
    (`consList (minsK ++ (mins ++ (m1 :: m :: ps))) rho =
       consList (minsK ++ mins ++ [m1; m]) (consList ps rho)` by
       (PURE_REWRITE_TAC[GSYM APPEND_ASSOC, consList_append, consList_def] >> REFL_TAC) >>
     asm_simp_tac bool_ss [IndSpec_indicesAt_def, FitsVals_liftCtx_liftN] >>
     irule IndSpec_Reader_fits_indices >> metis_tac[]) >>
  `FitsVals L M' phi' rho SS.toIndBase.params ps <=>
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
     metis_tac[IndSpec_Reader_fits_params] >>
  PURE_REWRITE_TAC[IndSpec_recCtxN_def, GSYM APPEND_ASSOC, listTheory.APPEND] >>
  asm_simp_tac bool_ss [FitsVals_cons, FitsVals_append, IndSpec_length_indicesAt, nestread4_fits_extras] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
   interp L M' phi' (consList (iss ++ (minsK ++ (mins ++ (m1 :: m :: ps)))) rho)
     (IndSpec_famVars SS (IndSpec_oN SS N)) = IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss` by
    (strip_tac >>
     `interp L M' phi' (consList iss (consList (minsK ++ mins ++ [m1; m]) (consList ps rho)))
        (IndSpec_famVars SS (IndSpec_oN SS N)) = IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss` by
       (irule IndSpec_Reader_read_famVars >> metis_tac[]) >>
     PURE_REWRITE_TAC[consList_append, consList_def] >>
     fs[consList_append, consList_def]) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.Reader.fits_rec1Ctx_iff  NestRead.lean:806 *)
Theorem IndSpec_Reader_fits_rec1Ctx_iff:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==> SS.nest = SOME N ==>
  !rho tt minsK mins m1 m ps.
  LENGTH minsK = NestInfo_nK N ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==>
  (!ps'. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps' ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps') SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps')) ==>
  (FitsVals L M' phi' rho (IndSpec_rec1Ctx SS N) ((tt :: minsK) ++ mins ++ [m1; m] ++ ps) <=>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
    L.Mem m (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) /\
    L.Mem m1 (interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\
    FitsVals L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\
    FitsVals L M' phi' (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\
    L.Mem tt (IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `LENGTH (minsK ++ mins ++ [m1; m]) = IndSpec_oN SS N` by
    metis_tac[nestread4_extras_length] >>
  `FitsVals L M' phi' rho SS.toIndBase.params ps <=>
   FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
     metis_tac[IndSpec_Reader_fits_params] >>
  PURE_REWRITE_TAC[IndSpec_rec1Ctx_def, GSYM APPEND_ASSOC, listTheory.APPEND] >>
  asm_simp_tac bool_ss [FitsVals_cons, nestread4_fits_extras] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
   interp L M' phi' (consList (minsK ++ (mins ++ (m1 :: m :: ps))) rho)
     (IndSpec_classTy SS N (IndSpec_oN SS N)) = IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps` by
    (strip_tac >>
     `interp L M' phi' (consList (minsK ++ mins ++ [m1; m]) (consList ps rho))
        (IndSpec_classTy SS N (IndSpec_oN SS N)) =
        IndSpec_classAt L SS M (MAP phi SS.toIndBase.lparams) N ps` by
       (simp[IndSpec_classAt_def] >> irule IndSpec_Reader_classTy_fit >> simp[] >> metis_tac[]) >>
     PURE_REWRITE_TAC[consList_append, consList_def] >>
     fs[consList_append, consList_def]) >>
  metis_tac[]
QED

Theorem nestread4_split_at:
  !xs a b. LENGTH xs = a + b ==>
  ?ys zs. xs = ys ++ zs /\ LENGTH ys = a /\ LENGTH zs = b
Proof
  rpt strip_tac >> qexistsl_tac [`TAKE a xs`, `DROP a xs`] >>
  simp[TAKE_DROP, LENGTH_TAKE_EQ, LENGTH_DROP] >> decide_tac
QED

Theorem nestread4_split_tail:
  !xs a b c. LENGTH xs = a + b + 2 + c ==>
  ?minsK mins m1 m ps. xs = minsK ++ mins ++ [m1; m] ++ ps /\
    LENGTH minsK = a /\ LENGTH mins = b /\ LENGTH ps = c
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`xs`, `a`, `b + 2 + c`] nestread4_split_at) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`minsK`, `ys`] strip_assume_tac) >>
  mp_tac (Q.SPECL [`ys`, `b`, `2+c`] nestread4_split_at) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`mins`, `zs`] strip_assume_tac) >>
  Cases_on `zs` >> fs[] >> Cases_on `t` >> fs[] >>
  qexistsl_tac [`minsK`, `mins`, `h`, `h'`, `t'`] >>
  simp[GSYM APPEND_ASSOC] >> decide_tac
QED

(* Lean: Fragment.IndSpec.fits_recCtxN_split  NestRead.lean:844 *)
Theorem IndSpec_fits_recCtxN_split:
  !SS (L : 'V lib) M' phi' N rho vs. IndLib L ==> FitsVals L M' phi' rho (IndSpec_recCtxN SS N) vs ==>
  ?tt iss minsK mins m1 m ps. vs = (tt :: iss) ++ minsK ++ mins ++ [m1; m] ++ ps /\
    LENGTH iss = IndSpec_nI SS /\ LENGTH minsK = NestInfo_nK N /\ LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `LENGTH vs = 1 + IndSpec_nI SS + IndSpec_oN SS N + IndSpec_nP SS` by
    metis_tac[FitsVals_length, IndSpec_length_recCtxN] >>
  Cases_on `vs` >- (sg `F` >- (qpat_x_assum `LENGTH [] = _` mp_tac >> simp_tac bool_ss [LENGTH] >> decide_tac) >> fs[]) >>
  rename1 `FitsVals L M' phi' rho _ (tt :: rest)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LENGTH, IndSpec_oN_def]) >>
  `LENGTH rest = IndSpec_nI SS + (NestInfo_nK N + IndSpec_n SS + 2 + IndSpec_nP SS)` by
    (qpat_x_assum `SUC (LENGTH rest) = _` mp_tac >> decide_tac) >>
  qpat_x_assum `LENGTH rest = _`
    (qx_choosel_then [`iss`, `xs`] strip_assume_tac o MATCH_MP nestread4_split_at) >>
  qpat_x_assum `LENGTH xs = _`
    (qx_choosel_then [`minsK`, `mins`, `m1`, `m`, `ps`] strip_assume_tac o MATCH_MP nestread4_split_tail) >>
  qexistsl_tac [`tt`, `iss`, `minsK`, `mins`, `m1`, `m`, `ps`] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, listTheory.APPEND] >> simp[]
QED

(* Lean: Fragment.IndSpec.fits_rec1Ctx_split  NestRead.lean:868 *)
Theorem IndSpec_fits_rec1Ctx_split:
  !SS (L : 'V lib) M' phi' N rho vs. IndLib L ==> FitsVals L M' phi' rho (IndSpec_rec1Ctx SS N) vs ==>
  ?tt minsK mins m1 m ps. vs = (tt :: minsK) ++ mins ++ [m1; m] ++ ps /\
    LENGTH minsK = NestInfo_nK N /\ LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `LENGTH vs = 1 + IndSpec_oN SS N + IndSpec_nP SS` by
    metis_tac[FitsVals_length, IndSpec_length_rec1Ctx] >>
  Cases_on `vs` >- (sg `F` >- (qpat_x_assum `LENGTH [] = _` mp_tac >> simp_tac bool_ss [LENGTH] >> decide_tac) >> fs[]) >>
  rename1 `FitsVals L M' phi' rho _ (tt :: rest)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LENGTH, IndSpec_oN_def]) >>
  `LENGTH rest = NestInfo_nK N + IndSpec_n SS + 2 + IndSpec_nP SS` by (qpat_x_assum `SUC (LENGTH rest) = _` mp_tac >> decide_tac) >>
  qpat_x_assum `LENGTH rest = _`
    (qx_choosel_then [`minsK`, `mins`, `m1`, `m`, `ps`] strip_assume_tac o MATCH_MP nestread4_split_tail) >>
  qexistsl_tac [`tt`, `minsK`, `mins`, `m1`, `m`, `ps`] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, listTheory.APPEND] >> simp[]
QED

(* Lean: Fragment.IndSpec.Reader.classArgs_read  NestRead.lean:891 *)
Theorem IndSpec_Reader_classArgs_read:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==> SS.nest = SOME N ==>
  !k vs ps rho. LENGTH vs = k ==> LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  MAP (interp L M' phi' (consList vs (consList ps rho))) (IndSpec_classArgs SS N k) =
    IndSpec_classArgsV L SS M (MAP phi SS.toIndBase.lparams) N ps (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  `!e. MEM e N.args ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e` by
    fs[IndSpec_NestScoped_def] >>
  `!e. MEM e N.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e` by
    fs[IndSpec_NestScoped_def] >>
  `!e. Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e ==>
    interp L M' phi' (consList vs (consList ps rho)) (Expr_liftN k e 0) =
    interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) e` by
    (rpt strip_tac >>
     `shiftE k 0 (consList vs (consList ps rho)) = consList ps rho` by metis_tac[shiftE_consList'] >>
     `interp L M' phi' (consList [] (consList ps rho)) e =
      interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList [] (envP L ps)) e` by
       (irule IndSpec_Reader_read >> simp[] >> metis_tac[LESS_EQ_REFL]) >>
     fs[interp_liftN, consList_def]) >>
  `!es. (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e) ==>
    MAP (\e. interp L M' phi' (consList vs (consList ps rho)) (Expr_liftN k e 0)) es =
    MAP (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)) es` by
    (rpt strip_tac >> irule MAP_CONG >> simp[] >> metis_tac[]) >>
  `REVERSE (MAP (interp L M' phi' (consList vs (consList ps rho))) (MAP (\e. Expr_liftN k e 0) N.idx)) =
    IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps` by
    simp[IndSpec_memberIdx_def, IndSpec_idxVals_def, MAP_MAP_o, o_DEF] >>
  `readEnv (IndSpec_nP SS) (shiftE k 0 (consList vs (consList ps rho))) = ps` by
    metis_tac[shiftE_consList', readEnv_consList] >>
  `interp L M' phi' (consList vs (consList ps rho)) (IndSpec_famAt SS k (MAP (\e. Expr_liftN k e 0) N.idx)) =
    IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)` by
    (irule IndSpec_Reader_famAt_fit >> metis_tac[]) >>
  `!e. MEM e (TAKE N.p N.args) ==> MEM e N.args` by metis_tac[TAKE_DROP, MEM_APPEND] >>
  `!e. MEM e (DROP N.p N.args) ==> MEM e N.args` by metis_tac[MEM_DROP_IMP] >>
  simp[IndSpec_classArgs_def, IndSpec_classArgsV_def, MAP_MAP_o, o_DEF] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.classFieldSet_classField  NestRead.lean:930 *)
Theorem IndSpec_classFieldSet_classField:
  !SS N (L : 'V lib) M. IndLib L ==> SS.nest = SOME N ==>
  !ls ps. IndSpec_adm L SS ls (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) =
    IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps) ==>
  !vs k. LENGTH vs = k ==>
  !f0. IndSpec_classFieldSet L SS M ls N (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
    (\x. T) ps vs (IndSpec_classField SS N k f0) =
  IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps vs (IndSpec_classField SS N k f0)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[nestread4_SetLib] >>
  Cases_on `f0` >>
  simp[IndSpec_classField_def, IndSpec_classFieldSet_def, IndSpec_fieldSet_def, IndSpec_sep_true] >>
  IF_CASES_TAC >> simp[IndSpec_classFieldSet_def, IndSpec_fieldSet_def, piCtx_nil, IndSpec_reflBody_def] >>
  `IndSpec_idxVals L SS M ls (consList vs (envP L ps)) (MAP (\e. Expr_liftN k e 0) N.idx) =
   IndSpec_memberIdx L SS M ls N ps` by
    (simp[IndSpec_memberIdx_def] >> metis_tac[IndSpec_idxVals_liftN]) >>
  fs[]
QED
