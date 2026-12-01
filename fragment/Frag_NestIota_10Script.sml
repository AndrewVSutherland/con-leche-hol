Theory Frag_NestIota_10
Libs intLib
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
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9

Theorem ni10_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def,UnivLib_def]
QED

Theorem ni10_reader3:
  IndLib L /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) phi
Proof
  rpt strip_tac >>
  drule_all IndSpec_reader3N >> disch_then (qspec_then `phi` mp_tac) >> simp[IndSpec_Reader2_def]
QED

Theorem ni10_scoped_field:
  IndSpec_Scoped SS env ==> MEM c SS.toIndBase.ctors ==>
  !i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[]
QED

Theorem ni10_oel_mem:
  oEL i xs = SOME x ==> MEM x xs
Proof
  simp[oEL_EQ_EL] >> metis_tac[EL_MEM]
QED

val ni10_scope_tac =
  qpat_x_assum `IndLib L /\ LevelOracle lo` (fn th => assume_tac th >> strip_assume_tac th) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped];

fun ni10_reader_tac ph =
  `IndSpec_Reader L SS env M ^ph (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) ^ph` by
    (irule ni10_reader3 >> metis_tac[]) >>
  `IndSpec_NestFit L SS M ^ph` by (drule_all IndSpec_nestFit >> simp[]);

fun ni10_field_tac vs =
  drule_all IndSpec_Reader_fits_fieldCtx >>
  disch_then (qspec_then vs (ACCEPT_TAC o CONJUNCT1));


(* Lean: Fragment.IndSpec.rec1_app_mem  NestIota.lean:1574 *)
Theorem IndSpec_rec1_app_mem:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !ps m1 m' mins minsK t. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
    phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> L.Mem m'
    (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
    (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList [m1; m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
    FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;
    m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==> L.Mem t (IndSpec_classAt L SS M (MAP
    (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps) ==> (FitsVals L (IndSpec_M3N L
    SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_rec1Ctx SS N) ((((t :: minsK) ++
    mins) ++ [m1; m']) ++ ps) /\ (L.Mem (appList L (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us))
    ((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++ [t])) (appList L m1 [t]) /\ (SpineOk L
    (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us)) ((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++
    REVERSE minsK) ++ [t]) /\ (~(IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)) ==> (appList L
    (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us)) ((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++
    REVERSE minsK) ++ [t]) = IndSpec_rec1Sem L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> t)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_scope_tac >>
  qabbrev_tac `ph = Level_substVal phi (IndSpec_recLparams SS) us` >>
  ni10_reader_tac ``ph:string->num`` >>
  `SetLib L` by metis_tac[ni10_setlib] >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `!ps'. FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps' ==>
    FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (envP L ps') SS.toIndBase.indices
      (IndSpec_memberIdx L SS M (MAP ph SS.toIndBase.lparams) N ps')` by
    (rpt strip_tac >> drule_all IndSpec_memberIdx_fits >> simp[]) >>
  `FitsVals L (IndSpec_M3N L SS M N) ph rho (IndSpec_rec1Ctx SS N) ((((t::minsK) ++ mins) ++ [m1;m']) ++ ps)` by
    (drule_all IndSpec_Reader_fits_rec1Ctx_iff >> simp[]) >>
  conj_tac >- simp[] >>
  `REVERSE ps ++ [m';m1] ++ REVERSE mins ++ REVERSE minsK ++ [t] =
    REVERSE ((((t::minsK) ++ mins) ++ [m1;m']) ++ ps)` by simp[REVERSE_APPEND,APPEND_ASSOC] >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  `IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us) = IndSpec_rec1Set L SS M N (MAP (Level_eval phi) us)` by
    simp[Once IndSpec_M3N_def] >>
  `L.Mem (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us))
      (interp L (IndSpec_M3N L SS M N) ph rho (IndSpec_rec1Type SS N))` by
    (drule_all IndSpec_rec1Set_mem >> disch_then (qspecl_then [`phi`,`rho`] mp_tac) >>
     simp[Abbr`ph`]) >>
  `CtxTy L (IndSpec_M3N L SS M N) ph rho (IndSpec_rec1Ctx SS N)` by
    (irule CtxWD_ty >> simp[] >>
     drule_all IndSpec_wd_rec1Type >> disch_then (qspecl_then [`ph`,`rho`] mp_tac) >>
     simp[IndSpec_rec1Type_eq,WellDenoted_mkPis]) >>
  qpat_x_assum `L.Mem _ (interp _ _ _ _ (IndSpec_rec1Type _ _))`
    (assume_tac o SIMP_RULE (srw_ss()) [ASSUME ``SetLib (L:'V lib)``,IndSpec_rec1Type_eq,interp_mkPis]) >>
  conj_tac >- (drule_all appList_mem_of_piCtx >> simp[IndSpec_read_rec1Body]) >>
  conj_tac >- (drule_all spineOk_of_piCtx >> simp[]) >>
  strip_tac >>
  drule_all IndSpec_rec1Set_eq >> disch_then (qspecl_then [`phi`,`rho`] mp_tac) >>
  disch_then (fn th => pure_once_rewrite_tac[th]) >>
  asm_simp_tac bool_ss [GSYM (ASSUME ``Abbrev (ph = Level_substVal phi (IndSpec_recLparams SS) us)`` |> REWRITE_RULE [markerTheory.Abbrev_def]),
       appList_lamCtx,IndSpec_rec1F_read]
QED

(* Lean: Fragment.IndSpec.ctor_appN  NestIota.lean:1631 *)
Theorem IndSpec_ctor_appN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho usj. (LENGTH usj = LENGTH SS.toIndBase.lparams) ==>
  !j c. (oEL j SS.toIndBase.ctors = SOME c) ==> !ps fs. (LENGTH ps = IndSpec_nP SS) ==> (LENGTH fs = LENGTH
    c.fields) ==> TeleFitV L (IndSpec_M3N L SS M N) (Level_substVal phi SS.toIndBase.lparams usj) rho
    (IndSpec_ctorType SS c) (REVERSE ps ++ REVERSE fs) ==> (FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
    phi SS.toIndBase.lparams usj) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
    (IndSpec_FitsFields L SS M (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams)
    (IndSpec_Fam L SS M (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) ps) ps
    c.fields fs /\ (appList L (IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) usj)) (REVERSE ps ++ REVERSE
    fs) = IndSpec_ctorVal L SS (MAP (Level_substVal phi SS.toIndBase.lparams usj) SS.toIndBase.lparams) j
    fs)))
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_scope_tac >>
  qabbrev_tac `ph = Level_substVal phi SS.toIndBase.lparams usj` >>
  ni10_reader_tac ``ph:string->num`` >>
  `SetLib L` by metis_tac[ni10_setlib] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[ni10_oel_mem] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    metis_tac[ni10_scoped_field] >>
  `LENGTH (REVERSE ps ++ REVERSE fs) = LENGTH (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
    (fs[IndSpec_nP_def,IndSpec_length_fieldCtx] >> intLib.ARITH_TAC) >>
  `LENGTH fs = LENGTH (IndSpec_fieldCtx SS c.fields)` by simp[IndSpec_length_fieldCtx] >>
  `FitsVals L (IndSpec_M3N L SS M N) ph rho SS.toIndBase.params ps /\
   FitsVals L (IndSpec_M3N L SS M N) ph (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs` by
    (qpat_x_assum `TeleFitV _ _ _ _ _ _` mp_tac >>
     simp[IndSpec_ctorType_def,TeleFitV_mkPis,REVERSE_APPEND,FitsVals_append]) >>
  `FitsVals L (IndSpec_M3N L SS M N) ph rho SS.toIndBase.params ps <=>
   FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    (drule_all IndSpec_Reader_fits_params >> disch_then (qspecl_then [`rho`,`ps`] ACCEPT_TAC)) >>
  `FitsVals L M (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by fs[] >>
  conj_tac >- simp[] >>
  `WellDenoted L (IndSpec_M3N L SS M N) ph rho (IndSpec_ctorType SS c)` by
    (drule_all IndSpec_wd_ctorTypeN >> simp[]) >>
  `SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) ph rho (IndSpec_ctorType SS c))` by
    (drule_all IndSpec_ty_ctorTypeN >> simp[]) >>
  drule_all IndSpec_Reader_idxFit_of_wd >> strip_tac >>
  `FitsVals L (IndSpec_M3N L SS M N) ph (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs <=>
   IndSpec_FitsFields L SS M (MAP ph SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP ph SS.toIndBase.lparams) ps) ps c.fields fs` by (ni10_field_tac `fs`) >>
  `IndSpec_FitsFields L SS M (MAP ph SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP ph SS.toIndBase.lparams) ps) ps c.fields fs` by fs[] >>
  conj_tac >- simp[] >>
  drule_all IndSpec_reader3N >> disch_then (qspec_then `ph` mp_tac) >> simp[IndSpec_Reader2_def] >> strip_tac >>
  `IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) usj) = IndSpec_ctorSet L SS M (MAP (Level_eval phi) usj) j c` by metis_tac[] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_Reader L SS env M ph (IndSpec_Fam L SS M) (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP ph SS.toIndBase.lparams))` by
    (irule IndSpec_reader1A >> simp[] >> rpt strip_tac >> drule_all IndSpec_fam_adm >> simp[]) >>
  qpat_x_assum `IndSpec_Reader _ _ _ _ _ _ (IndSpec_M3N _ _ _ _) _` kall_tac >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    (drule_all IndSpec_Reader_fits_params >> disch_then (qspecl_then [`base L`,`ps`] mp_tac) >> simp[]) >>
  `!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
     IndSpec_IdxFitAt L SS M ph ps (IndSpec_earlier fs k) f` by metis_tac[] >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (consList ps (base L)) (IndSpec_fieldCtx SS c.fields) fs` by
    (drule_all IndSpec_Reader_fits_fieldCtx_of_idx >> simp[]) >>
  `FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP ph SS.toIndBase.lparams)) (base L) (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) (fs ++ ps)` by
    simp[FitsVals_append] >>
  `MAP ph SS.toIndBase.lparams = MAP (Level_eval phi) usj` by
    (simp[Abbr`ph`] >> drule_all IndSpec_lparams_map_substValN >> simp[]) >>
  pop_assum (fn th =>
    qpat_x_assum `FitsVals _ (IndSpec_M1 _ _ _) _ _ (_ ++ _) (_ ++ _)`
      (assume_tac o REWRITE_RULE [th]) >> assume_tac th) >>
  simp[IndSpec_ctorSet_def,GSYM REVERSE_APPEND,appList_lamCtx,consList_append,readEnv_consList]
QED

Theorem ni10_two:
  !xs:'a list. 2 <= LENGTH xs ==> ?x y rs. xs = x::y::rs
Proof
  Cases >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem ni10_split:
  !xs:'a list. !a b d e. LENGTH xs = a + b + d + 2 + e ==>
    ?ys zs ws x y rs. xs = ys ++ zs ++ ws ++ [x;y] ++ rs /\
      LENGTH ys = a /\ LENGTH zs = b /\ LENGTH ws = d /\ LENGTH rs = e
Proof
  rpt strip_tac >>
  `!l:'a list. !n. n <= LENGTH l ==> ?u v. l = u ++ v /\ LENGTH u = n` by
    (rpt strip_tac >> qexistsl_tac [`TAKE n l`,`DROP n l`] >> simp[TAKE_DROP,LENGTH_TAKE]) >>
  qspecl_then [`xs`,`a`] mp_tac (ASSUME ``!l:'a list. !n. n <= LENGTH l ==> ?u v. l = u ++ v /\ LENGTH u = n``) >>
  impl_tac >- intLib.ARITH_TAC >> disch_then (qx_choose_then `ys` (qx_choose_then `r1` strip_assume_tac)) >>
  qspecl_then [`r1`,`b`] mp_tac (ASSUME ``!l:'a list. !n. n <= LENGTH l ==> ?u v. l = u ++ v /\ LENGTH u = n``) >>
  impl_tac >- (fs[LENGTH_APPEND] >> intLib.ARITH_TAC) >> disch_then (qx_choose_then `zs` (qx_choose_then `r2` strip_assume_tac)) >>
  qspecl_then [`r2`,`d`] mp_tac (ASSUME ``!l:'a list. !n. n <= LENGTH l ==> ?u v. l = u ++ v /\ LENGTH u = n``) >>
  impl_tac >- (fs[LENGTH_APPEND] >> intLib.ARITH_TAC) >> disch_then (qx_choose_then `ws` (qx_choose_then `r3` strip_assume_tac)) >>
  `2 <= LENGTH r3` by (fs[LENGTH_APPEND] >> intLib.ARITH_TAC) >>
  drule ni10_two >> disch_then (qx_choose_then `x` (qx_choose_then `y` (qx_choose_then `rs` assume_tac))) >>
  qexistsl_tac [`ys`,`zs`,`ws`,`x`,`y`,`rs`] >> gvs[APPEND_ASSOC] >> intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.fits_ruleCtxN_split  NestIota.lean:1668 *)
Theorem IndSpec_fits_ruleCtxN_split:
  IndLib (L : 'V lib) ==>
  !env SS N M. BlockModel L env M ==>
  !phir rho c vs. FitsVals L (IndSpec_M3N L SS M N) phir rho (IndSpec_ruleCtxN SS N c) vs ==>
  ?fs minsK mins m1 m' ps. (vs = ((((fs ++ minsK) ++ mins) ++ [m1; m']) ++ ps)) /\ ((LENGTH fs = LENGTH
    c.fields) /\ ((LENGTH minsK = NestInfo_nK N) /\ ((LENGTH mins = IndSpec_n SS) /\ (LENGTH ps = IndSpec_nP
    SS))))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[ni10_setlib] >>
  `LENGTH vs = LENGTH (IndSpec_ruleCtxN SS N c)` by metis_tac[FitsVals_length] >>
  irule ni10_split >> fs[IndSpec_length_ruleCtxN,IndSpec_oN_def] >> intLib.ARITH_TAC
QED

Theorem ni10_rule_split:
  SetLib L ==> LENGTH fs = LENGTH c.fields ==>
  LENGTH os = IndSpec_oN SS N ==>
  (FitsVals L MM phi rho (IndSpec_ruleCtxN SS N c) ((fs ++ os) ++ ps) <=>
   FitsVals L MM phi rho SS.toIndBase.params ps /\
   FitsVals L MM phi (consList ps rho) (IndSpec_extrasN SS N) os /\
   FitsVals L MM phi (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `LENGTH (fs ++ os) = LENGTH (IndSpec_fieldCtxAt SS c (IndSpec_oN SS N) ++ IndSpec_extrasN SS N)` by
    simp[IndSpec_length_fieldCtxAt,IndSpec_length_extrasN] >>
  `LENGTH fs = LENGTH (IndSpec_fieldCtxAt SS c (IndSpec_oN SS N))` by simp[IndSpec_length_fieldCtxAt] >>
  simp[IndSpec_ruleCtxN_def,FitsVals_append,IndSpec_fieldCtxAt_def,FitsVals_liftCtx_liftN]
QED

val ni10_rule_tac =
  ni10_scope_tac >> ni10_reader_tac ``phir:string->num`` >>
  `SetLib L` by metis_tac[ni10_setlib] >>
  `LENGTH ((minsK ++ mins) ++ [m1;m']) = IndSpec_oN SS N` by
    (simp[IndSpec_oN_def] >> intLib.ARITH_TAC);


(* Lean: Fragment.IndSpec.fits_ruleCtxN'  NestIota.lean:1687 *)
Theorem IndSpec_fits_ruleCtxN':
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phir rho c. (!i f. (oEL i c.fields = SOME f) ==> IndSpec_fieldScoped SS env ((LENGTH c.fields - 1) - i) f)
    ==>
  !fs minsK mins m1 m' ps. (LENGTH fs = LENGTH c.fields) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==> (FitsVals L M (IndSpec_psi SS (MAP phir
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> CtxWD L (IndSpec_M3N L SS M N) phir (consList
    ps rho) (IndSpec_fieldCtx SS c.fields)) ==> (FitsVals L (IndSpec_M3N L SS M N) phir rho (IndSpec_ruleCtxN
    SS N c) ((((fs ++ minsK) ++ mins) ++ [m1; m']) ++ ps) <=> (FitsVals L M (IndSpec_psi SS (MAP phir
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ (L.Mem m' (interp L (IndSpec_M3N L SS M N) phir
    (consList ps rho) (IndSpec_motiveTy SS)) /\ (L.Mem m1 (interp L (IndSpec_M3N L SS M N) phir (cons m'
    (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\ (FitsVals L (IndSpec_M3N L SS M N) phir (consList [m1; m']
    (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\ (FitsVals L (IndSpec_M3N L SS M N) phir (consList (mins
    ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\ IndSpec_FitsFields L SS M (MAP phir
    SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_rule_tac >>
  `FitsVals L (IndSpec_M3N L SS M N) phir rho SS.toIndBase.params ps <=>
    FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    (drule_all IndSpec_Reader_fits_params >> simp[]) >>
  `(((((fs ++ minsK) ++ mins) ++ [m1;m']) ++ ps)) = (fs ++ ((minsK ++ mins) ++ [m1;m'])) ++ ps` by
    simp[APPEND_ASSOC] >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  simp[ni10_rule_split] >>
  drule_all IndSpec_fits_extrasN_iff' >>
  disch_then (qspecl_then [`phir`,`rho`,`ps`,`m1`,`m'`] (fn th => pure_once_rewrite_tac[th])) >>
  eq_tac >> strip_tac >>
  `CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by metis_tac[] >>
  `FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs <=>
   IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs` by (ni10_field_tac `fs`) >>
  fs[]
QED

(* Lean: Fragment.IndSpec.fits_ruleCtxN  NestIota.lean:1723 *)
Theorem IndSpec_fits_ruleCtxN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phir rho c. MEM c SS.toIndBase.ctors ==>
  !fs minsK mins m1 m' ps. (LENGTH fs = LENGTH c.fields) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==> (FitsVals L (IndSpec_M3N L SS M N) phir rho
    (IndSpec_ruleCtxN SS N c) ((((fs ++ minsK) ++ mins) ++ [m1; m']) ++ ps) <=> (FitsVals L M (IndSpec_psi SS
    (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ (L.Mem m' (interp L (IndSpec_M3N L SS
    M N) phir (consList ps rho) (IndSpec_motiveTy SS)) /\ (L.Mem m1 (interp L (IndSpec_M3N L SS M N) phir
    (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\ (FitsVals L (IndSpec_M3N L SS M N) phir (consList
    [m1; m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\ (FitsVals L (IndSpec_M3N L SS M N) phir
    (consList (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\ IndSpec_FitsFields L SS
    M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields
    fs))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_scope_tac >>
  irule IndSpec_fits_ruleCtxN' >> asm_simp_tac bool_ss [] >>
  conj_tac >- (rpt strip_tac >> drule_all IndSpec_wdFieldCtxN >> simp[]) >>
  qexistsl_tac [`env`,`lo`] >> asm_simp_tac bool_ss [] >> metis_tac[ni10_scoped_field]
QED

(* Lean: Fragment.IndSpec.fits_ruleCtxK  NestIota.lean:1738 *)
Theorem IndSpec_fits_ruleCtxK:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phir rho. (!ps'. FitsVals L (IndSpec_M3N L SS M N) phir rho SS.toIndBase.params ps' ==> CtxWD L
    (IndSpec_M3N L SS M N) phir (consList ps' rho) (IndSpec_extrasN SS N)) ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> !fs minsK mins m1 m' ps. (LENGTH fs = LENGTH (IndSpec_classCtor SS N
    c).fields) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH mins = IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP
    SS) ==> (FitsVals L (IndSpec_M3N L SS M N) phir rho (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c))
    ((((fs ++ minsK) ++ mins) ++ [m1; m']) ++ ps) <=> (FitsVals L M (IndSpec_psi SS (MAP phir
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ (L.Mem m' (interp L (IndSpec_M3N L SS M N) phir
    (consList ps rho) (IndSpec_motiveTy SS)) /\ (L.Mem m1 (interp L (IndSpec_M3N L SS M N) phir (cons m'
    (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\ (FitsVals L (IndSpec_M3N L SS M N) phir (consList [m1; m']
    (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\ (FitsVals L (IndSpec_M3N L SS M N) phir (consList (mins
    ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\ IndSpec_FitsFields L SS M (MAP phir
    SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N
    c).fields fs))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_rule_tac >>
  `IndSpec_Scoped (NestInfo_KS N) env` by (drule_all IndSpec_K_law >> simp[]) >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `MEM c N.K.ctors` by metis_tac[ni10_oel_mem] >>
  `!i f. oEL i (IndSpec_classCtor SS N c).fields = SOME f ==>
      IndSpec_fieldScoped SS env (LENGTH (IndSpec_classCtor SS N c).fields - 1 - i) f` by
    metis_tac[IndSpec_classCtor_fieldScoped] >>
  `FitsVals L (IndSpec_M3N L SS M N) phir rho SS.toIndBase.params ps <=>
    FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    (drule_all IndSpec_Reader_fits_params >> simp[]) >>
  `(((((fs ++ minsK) ++ mins) ++ [m1;m']) ++ ps)) = (fs ++ ((minsK ++ mins) ++ [m1;m'])) ++ ps` by
    simp[APPEND_ASSOC] >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  simp[ni10_rule_split] >>
  drule_all IndSpec_fits_extrasN_iff' >>
  disch_then (qspecl_then [`phir`,`rho`,`ps`,`m1`,`m'`] (fn th => pure_once_rewrite_tac[th])) >>
  eq_tac >> strip_tac >>
  `CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_extrasN SS N)` by metis_tac[] >>
  `CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)` by
    (drule_all IndSpec_wdFieldCtxK >> simp[]) >>
  `FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields) fs <=>
   IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs` by (ni10_field_tac `fs`) >>
  fs[]
QED

(* Lean: Fragment.IndSpec.wd_fieldDomN  NestIota.lean:1777 *)
Theorem IndSpec_wd_fieldDomN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phir rho c. (!i f. (oEL i c.fields = SOME f) ==> IndSpec_fieldScoped SS env ((LENGTH c.fields - 1) - i) f)
    ==>
  !ps fs. (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base
    L) SS.toIndBase.params ps ==> CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS
    c.fields) ==> IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir
    SS.toIndBase.lparams) ps) ps c.fields fs ==> !k f. (oEL ((LENGTH c.fields - 1) - k) c.fields = SOME f) ==>
    (k < LENGTH c.fields) ==> WellDenoted L (IndSpec_M3N L SS M N) phir (consList (IndSpec_earlier fs k)
    (consList ps rho)) (IndSpec_fieldDom SS k f)
Proof
  rpt (gen_tac ORELSE disch_tac) >> ni10_scope_tac >> ni10_reader_tac ``phir:string->num`` >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs <=>
   IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs` by (ni10_field_tac `fs`) >>
  `FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs` by fs[] >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - k) = k` by intLib.ARITH_TAC >>
  `oEL (LENGTH c.fields - 1 - k) (IndSpec_fieldCtx SS c.fields) = SOME (IndSpec_fieldDom SS k f)` by
    simp[IndSpec_fieldCtx_getElemQ] >>
  `FitsVals L (IndSpec_M3N L SS M N) phir (consList ps rho)
    (DROP (LENGTH c.fields - 1 - k + 1) (IndSpec_fieldCtx SS c.fields))
    (DROP (LENGTH c.fields - 1 - k + 1) fs)` by (irule IndSpec_FitsVals_drop >> simp[]) >>
  drule_all IndSpec_CtxWD_getElemQ >>
  `LENGTH c.fields - 1 - k + 1 = LENGTH fs - k` by intLib.ARITH_TAC >> simp[IndSpec_earlier_def]
QED
