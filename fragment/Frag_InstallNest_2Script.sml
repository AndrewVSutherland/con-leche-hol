Theory Frag_InstallNest_2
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
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3
  Frag_BlockModel_4 Frag_InstallNest_1

(* Lean: Fragment.IndSpec.OkN.ctorOf?_aux  InstallNest.lean:114 *)
Theorem IndSpec_OkN_ctorOfQ_aux:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> IndSpec_ctorOfQ SS N.aux = NONE
Proof
  strip_tac >> strip_tac >> irule IndSpec_ctorOfQ_none >>
  fs[IndSpec_OkN_def, MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.OkN.K_stored  InstallNest.lean:120 *)
Theorem IndSpec_OkN_K_stored:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> ?ci. Env_findQ env N.K.name = SOME ci /\
    ci.kind = ConstKind_induct (NestInfo_nPK N) 0 (MAP (\c. c.name) N.K.ctors) (IndBase_spec N.K)
Proof
  rpt gen_tac >> strip_tac >> simp[IndSpec_OkN_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.OkN.large_never  InstallNest.lean:125 *)
Theorem IndSpec_OkN_large_never:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> SS.toIndBase.large ==> IndSpec_NeverProp lo SS
Proof
  simp[IndSpec_OkN_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.agree_M₃N  InstallNest.lean:129 *)
Theorem IndSpec_agree_M3N:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !M. AgreeOn env M (IndSpec_M3N L SS M N)
Proof
  strip_tac >> strip_tac >> rw[AgreeOn_def] >>
  `!x. MEM x (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                MAP (\c. c.name) SS.toIndBase.ctors) ==> c <> x` by
    (fs[IndSpec_OkN_def] >> metis_tac[optionTheory.IS_SOME_DEF]) >>
  `IndSpec_ctorOfQ SS c = NONE` by
    (irule IndSpec_ctorOfQ_none >> fs[MEM_MAP] >> metis_tac[]) >>
  fs[IndSpec_M3N_def, IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def]
QED

(* Lean: Fragment.IndSpec.lparams_map_substValN  InstallNest.lean:145 *)
Theorem IndSpec_lparams_map_substValN:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !phi ls. LENGTH ls = LENGTH SS.toIndBase.lparams ==>
  MAP (Level_substVal phi SS.toIndBase.lparams ls) SS.toIndBase.lparams = MAP (Level_eval phi) ls
Proof
  rw[IndSpec_OkN_def] >> irule map_substVal_eq >>
  fs[IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.K_law  InstallNest.lean:157 *)
Theorem IndSpec_K_law:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> IndSpec_Scoped (NestInfo_KS N) env /\ IndSpec_NoCont (NestInfo_KS N) /\
  Env_findQ env N.K.name = SOME (IndSpec_indInfo (NestInfo_KS N)) /\
  (!j c. oEL j N.K.ctors = SOME c ==> Env_findQ env c.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) c)) /\
  (!ls. M N.K.name ls = IndSpec_famSet L (NestInfo_KS N) M ls) /\
  (!j c. oEL j N.K.ctors = SOME c ==> !ls. M c.name ls = IndSpec_ctorSet L (NestInfo_KS N) M ls j c) /\
  (!ls ps. FitsVals L M (IndSpec_psi (NestInfo_KS N) ls) (base L) (NestInfo_KS N).toIndBase.params ps ==>
    IndSpec_DomsBounded L (NestInfo_KS N) M ls ps)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> disch_tac >>
  drule_all IndSpec_OkN_K_stored >> strip_tac >>
  fs[BlockModel_def] >>
  `IndSpec_BlockLaw L (NestInfo_KS N) env M` by
    (simp[NestInfo_KS_def] >> metis_tac[]) >>
  pop_assum mp_tac >>
  rw[IndSpec_BlockLaw_def, NestInfo_KS_def, IndBase_spec_def]
QED

(* Lean: Fragment.IndSpec.lamCtx_instL  InstallNest.lean:169 *)
Theorem IndSpec_lamCtx_instL:
  IndLib (L : 'V lib) ==> lamCtx L M phi rho (MAP (Expr_instL ps ls) Gamma) FF =
  lamCtx L M (Level_substVal phi ps ls) rho Gamma FF
Proof
  strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qid_spec_tac `FF` >> Induct_on `Gamma` >>
  simp[lamCtx_def, interp_instL]
QED

(* Lean: Fragment.IndSpec.FitsVals_instL  InstallNest.lean:183 *)
Theorem IndSpec_FitsVals_instL:
  IndLib (L : 'V lib) ==> (FitsVals L M phi rho (MAP (Expr_instL ps ls) Gamma) vs <=>
   FitsVals L M (Level_substVal phi ps ls) rho Gamma vs)
Proof
  strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qid_spec_tac `vs` >> Induct_on `Gamma` >> Cases_on `vs` >>
  simp[FitsVals_def, interp_instL]
QED

Theorem OkN_nestScoped_local:
  IndSpec_OkN lo SS N env ==> SS.nest = SOME N /\ IndSpec_NestScoped SS env
Proof
  simp[IndSpec_OkN_def, IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.lsK_eq_map  InstallNest.lean:194 *)
Theorem IndSpec_lsK_eq_map:
  LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !phi. IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N = MAP (Level_eval phi) N.lsK
Proof
  strip_tac >> strip_tac >> drule OkN_nestScoped_local >>
  strip_tac >> fs[IndSpec_NestScoped_def] >>
  first_x_assum (qspec_then `N` mp_tac) >> rw[IndSpec_lsK_def, MAP_EQ_f] >>
  irule Level_eval_congr >> qexists_tac `SS.toIndBase.lparams` >>
  simp[GSYM IndSpec_psi_map_agree]
QED

(* Lean: Fragment.IndSpec.agree_paramsK  InstallNest.lean:203 *)
Theorem IndSpec_agree_paramsK:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !M'. AgreeOn env M M' ==> !phi rho.
  CtxAgree L M' M (Level_substVal phi N.K.lparams N.lsK) (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) rho (base L) (NestInfo_KS N).toIndBase.params
Proof
  rpt strip_tac >>
  drule_all IndSpec_K_law >> strip_tac >>
  drule OkN_nestScoped_local >> strip_tac >>
  `LENGTH N.lsK = LENGTH N.K.lparams` by fs[IndSpec_NestScoped_def] >>
  drule_all IndSpec_lsK_eq_map >> strip_tac >>
  simp[CtxAgree_def] >> rpt strip_tac >>
  `Expr_Scoped env (NestInfo_KS N).toIndBase.lparams
      (IndSpec_nP (NestInfo_KS N) - 1 - i) AA` by fs[IndSpec_Scoped_def] >>
  irule interp_spec >> simp[] >>
  qexistsl_tac [`env`, `IndSpec_nP (NestInfo_KS N) - 1 - i`,
                `(NestInfo_KS N).toIndBase.lparams`] >>
  simp[] >> conj_tac
  >- simp[IndSpec_psi_def, NestInfo_KS_def, IndBase_spec_def, valOf_map_eval] >>
  conj_tac
  >- (`SetLib L` by fs[IndLib_def, UnivLib_def] >>
      drule_all FitsVals_length >> strip_tac >>
      rw[] >> irule consList_agree_lt >> fs[IndSpec_nP_def]) >>
  fs[AgreeOn_def]
QED

(* Lean: Fragment.IndSpec.famSetK_eq  InstallNest.lean:222 *)
Theorem IndSpec_famSetK_eq:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !M'. AgreeOn env M M' ==> !phi.
  IndSpec_famSet L (NestInfo_KS N) M (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N) =
  lamCtx L M' phi (base L) (MAP (Expr_instL N.K.lparams N.lsK) (NestInfo_KS N).toIndBase.params)
    (\rho'. IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N) (readEnv (IndSpec_nP (NestInfo_KS N)) rho') [])
Proof
  rpt strip_tac >>
  drule OkN_nestScoped_local >> strip_tac >>
  `(NestInfo_KS N).toIndBase.indices = []` by
    fs[IndSpec_NestScoped_def, NestInfo_Positive_def, NestInfo_KS_def, IndBase_spec_def] >>
  simp[IndSpec_famSet_def, IndSpec_famSetF_def, IndSpec_lamCtx_instL,
       IndSpec_nI_def, shiftE_zero_zero, readEnv_def, COUNT_LIST_def] >>
  once_rewrite_tac[EQ_SYM_EQ] >>
  irule lamCtx_congr2 >> simp[] >>
  irule IndSpec_agree_paramsK >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.memberLevel_eq  InstallNest.lean:238 *)
Theorem IndSpec_memberLevel_eq:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ell. oEL (NestInfo_nPK N - 1 - N.p) N.K.params = SOME (Expr_sort ell) ==>
  Level_eval (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) ell = IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)
Proof
  rpt strip_tac >>
  drule_all IndSpec_K_law >> strip_tac >>
  drule OkN_nestScoped_local >> strip_tac >>
  `LENGTH N.lsK = LENGTH N.K.lparams` by fs[IndSpec_NestScoped_def] >>
  `Level_paramsIn N.K.lparams ell` by
    (qpat_x_assum `IndSpec_Scoped (NestInfo_KS N) env` mp_tac >>
     simp[IndSpec_Scoped_def, NestInfo_KS_def, IndBase_spec_def] >>
     disch_then (mp_tac o CONJUNCT1) >>
     disch_then (drule_then mp_tac) >>
     simp[Expr_Scoped_def, Expr_lparamsIn_def]) >>
  `lo.eq (Level_subst N.K.lparams N.lsK ell) SS.toIndBase.sort` by
    fs[IndSpec_OkN_def, NestInfo_memberLevel_def] >>
  `Level_eval (Level_substVal (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
       N.K.lparams N.lsK) ell = IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)` by
    (qpat_x_assum `LevelOracle lo` (mp_tac o REWRITE_RULE[LevelOracle_def]) >>
     disch_then (qspecl_then [`Level_subst N.K.lparams N.lsK ell`,
                              `SS.toIndBase.sort`] mp_tac o CONJUNCT2) >>
     simp[IndSpec_u0_def, Level_eval_subst]) >>
  pop_assum (fn th => once_rewrite_tac[GSYM th]) >>
  irule Level_eval_congr >> qexists_tac `N.K.lparams` >>
  simp[IndSpec_lsK_def, IndSpec_psi_def, NestInfo_KS_def, IndBase_spec_def, valOf_map_eval]
QED

(* Lean: Fragment.IndSpec.FitsVals_split  InstallNest.lean:257 *)
Theorem IndSpec_FitsVals_split:
  IndLib (L : 'V lib) ==> LENGTH vs1 = LENGTH Gamma1 ==>
  (FitsVals L M phi rho (Gamma1 ++ (DD :: Gamma2)) (vs1 ++ (x :: vs2)) <=>
   FitsVals L M phi rho Gamma2 vs2 /\ L.Mem x (interp L M phi (consList vs2 rho) DD) /\
   FitsVals L M phi (consList (x :: vs2) rho) Gamma1 vs1)
Proof
  strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[FitsVals_append, FitsVals_cons, CONJ_ASSOC]
QED

(* Lean: Fragment.IndSpec.FitsVals_psK_replace  InstallNest.lean:270 *)
Theorem IndSpec_FitsVals_psK_replace:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps G X. FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M (MAP phi SS.toIndBase.lparams) N ps G) ==>
  L.Mem X (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams))) ==>
  FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M (MAP phi SS.toIndBase.lparams) N ps X)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  drule OkN_nestScoped_local >> strip_tac >>
  `NestInfo_Positive N /\ LENGTH N.args + 1 = NestInfo_nPK N` by
    fs[IndSpec_NestScoped_def] >>
  qpat_x_assum `NestInfo_Positive N` mp_tac >> simp[NestInfo_Positive_def] >> strip_tac >>
  qabbrev_tac `k = NestInfo_nPK N - 1 - N.p` >>
  `k < LENGTH N.K.params` by (fs[Abbr`k`, NestInfo_nPK_def] >> decide_tac) >>
  `k <= LENGTH N.K.params` by decide_tac >>
  `oEL k N.K.params = SOME (Expr_sort ell)` by fs[Abbr`k`] >>
  qabbrev_tac `front = TAKE k N.K.params` >>
  qabbrev_tac `back = DROP (k + 1) N.K.params` >>
  `EL k N.K.params = Expr_sort ell` by fs[oEL_EQ_EL] >>
  sg `(NestInfo_KS N).toIndBase.params = front ++ Expr_sort ell :: back`
  >- (simp[NestInfo_KS_def, IndBase_spec_def, Abbr`front`, Abbr`back`] >>
      `DROP k N.K.params = Expr_sort ell :: DROP (k + 1) N.K.params` by
        metis_tac[DROP_EL_CONS] >>
      `TAKE k N.K.params ++ DROP k N.K.params = N.K.params` by REWRITE_TAC[TAKE_DROP] >>
      PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> metis_tac[]) >>
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  qabbrev_tac `phiK = IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)` >>
  qabbrev_tac `ys = REVERSE (IndSpec_argsAfter L SS M ls N ps)` >>
  qabbrev_tac `zs = REVERSE (IndSpec_argsBefore L SS M ls N ps)` >>
  `!Y. IndSpec_psK L SS M ls N ps Y = ys ++ Y :: zs` by
    simp[IndSpec_psK_def, IndSpec_classArgsV_def, IndSpec_argsBefore_def,
         IndSpec_argsAfter_def, Abbr`ys`, Abbr`zs`, REVERSE_APPEND, APPEND_ASSOC] >>
  `LENGTH ys = LENGTH front` by
    (simp[Abbr`ys`, Abbr`front`, LENGTH_TAKE, IndSpec_length_argsAfter] >> simp[Abbr`k`]) >>
  qpat_x_assum `FitsVals L M phiK (base L) _ _` mp_tac >>
  simp[IndSpec_FitsVals_split] >> strip_tac >> conj_tac
  >- (simp[interp_sort] >>
      `Level_eval phiK ell = IndSpec_u0 SS ls` by
        (simp[Abbr`phiK`, Abbr`ls`] >>
         irule IndSpec_memberLevel_eq >> metis_tac[]) >> fs[]) >>
  `CtxAgree L M M phiK phiK (consList (G :: zs) (base L))
              (consList (X :: zs) (base L)) front` by
    (rw[CtxAgree_def] >>
     `LENGTH vs = LENGTH (DROP (i + 1) front)` by metis_tac[FitsVals_length] >>
     `LENGTH front = k` by simp[Abbr`front`, LENGTH_TAKE] >>
     `i < k` by fs[oEL_EQ_EL] >>
     `oEL i N.K.params = SOME AA` by
       (qunabbrev_tac `front` >> metis_tac[oEL_TAKE_E]) >>
     `~ Expr_usesVar (NestInfo_nPK N - 2 - i - N.p) AA` by
       (qpat_x_assum `!i A. oEL i N.K.params = SOME A ==> _` (qspecl_then [`i`, `AA`] mp_tac) >>
        fs[Abbr`k`]) >>
     irule interp_usesVar >> simp[consList_cons] >> rpt strip_tac >>
     irule consList_cons_agree >>
     `LENGTH vs = NestInfo_nPK N - 2 - i - N.p` by
       (fs[LENGTH_DROP] >> fs[Abbr`k`] >> decide_tac) >> metis_tac[]) >>
  drule_then (drule_then (fn th => irule (iffLR (SPEC_ALL th)))) FitsVals_congr2 >>
  first_assum ACCEPT_TAC
QED
