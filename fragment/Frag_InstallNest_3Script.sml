Theory Frag_InstallNest_3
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
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2

Theorem installNest_setLib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem installNest_infer:
  SetLib L /\ EnvModel L env M /\ LevelOracle lo /\
  Infer lo env Gamma e TT /\ Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho e /\ WellDenoted L M phi rho TT /\
  SetLib_IsTy L (interp L M phi rho TT) /\
  L.Mem (interp L M phi rho e) (interp L M phi rho TT)
Proof
  strip_tac >>
  drule_then (qspecl_then [`env`,`M`] mp_tac) infer_sound >>
  simp[InferSem_def] >> disch_then (qspecl_then [`phi`,`lo`,`Gamma`,`e`,`TT`] mp_tac) >> simp[]
QED

Theorem installNest_oEL_split:
  oEL i xs = SOME x ==> xs = TAKE i xs ++ x :: DROP (i + 1) xs
Proof
  strip_tac >> fs[oEL_EQ_EL] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM (Q.SPECL [`i`,`xs`] TAKE_DROP)))) >>
  simp[DROP_EL_CONS]
QED

(* Lean: Fragment.IndSpec.FitsVals_psK_member  InstallNest.lean:328 *)
Theorem IndSpec_FitsVals_psK_member:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !phi ps G. FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M (MAP phi SS.toIndBase.lparams) N ps G) ==>
  L.Mem G (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[installNest_setLib] >>
  `NestInfo_Positive N /\ LENGTH N.args + 1 = NestInfo_nPK N` by
    (drule_all IndSpec_OkN_nestScoped >> drule_all IndSpec_OkN_nest >>
     simp[IndSpec_NestScoped_def] >> metis_tac[]) >>
  `N.p < NestInfo_nPK N /\ ?ell. oEL (NestInfo_nPK N - 1 - N.p) N.K.params = SOME (Expr_sort ell)` by
    fs[NestInfo_Positive_def] >>
  qabbrev_tac `i = NestInfo_nPK N - 1 - N.p` >>
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  qabbrev_tac `vs = REVERSE (IndSpec_argsAfter L SS M ls N ps)` >>
  qabbrev_tac `ws = REVERSE (IndSpec_argsBefore L SS M ls N ps)` >>
  `LENGTH vs = LENGTH (TAKE i N.K.params)` by
    (imp_res_tac oEL_EQ_EL >>
     simp[Abbr`vs`, LENGTH_TAKE] >>
     metis_tac[IndSpec_length_argsAfter]) >>
  `IndSpec_psK L SS M ls N ps G = vs ++ G :: ws` by
    simp[Abbr`vs`, Abbr`ws`, IndSpec_psK_eq, IndSpec_argsAfter_def, IndSpec_argsBefore_def] >>
  `N.K.params = TAKE i N.K.params ++ Expr_sort ell :: DROP (i + 1) N.K.params` by
    metis_tac[installNest_oEL_split] >>
  qpat_x_assum `FitsVals _ _ _ _ _ _` mp_tac >>
  ` (NestInfo_KS N).toIndBase.params = N.K.params` by simp[NestInfo_KS_def, IndBase_spec_def] >>
  simp[] >>
  ONCE_REWRITE_TAC[ASSUME ``N.K.params = TAKE i N.K.params ++ Expr_sort ell :: DROP (i + 1) N.K.params``] >>
  simp[IndSpec_FitsVals_split, interp_sort] >>
  `Level_eval (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)) ell = IndSpec_u0 SS ls` by
    metis_tac[IndSpec_memberLevel_eq] >>
  fs[]
QED

(* Lean: Fragment.IndSpec.univ_of_sortN_of  InstallNest.lean:362 *)
Theorem IndSpec_univ_of_sortN_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> EnvModel L (IndSpec_envInd SS env) MX ==>
  Infer lo (IndSpec_envInd SS env) Gamma AA s ==> Red lo (IndSpec_envInd SS env) Gamma s (Expr_sort v) ==>
  !phi rho. Sat L MX phi Gamma rho ==> L.Mem (interp L MX phi rho AA) (L.univv (Level_eval phi v))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[installNest_setLib] >>
  `WellDenoted L MX phi rho s /\ SetLib_IsTy L (interp L MX phi rho s) /\
   L.Mem (interp L MX phi rho AA) (interp L MX phi rho s)` by
    metis_tac[installNest_infer] >>
  `interp L MX phi rho s <> L.pt` by metis_tac[SetLib_IsTy_ne_pt] >>
  `interp L MX phi rho s = interp L MX phi rho (Expr_sort v)` by
    (drule_then (qspecl_then [`IndSpec_envInd SS env`,`MX`] mp_tac) red_sound >>
     simp[RedSem_def] >> disch_then (qspecl_then [`phi`,`lo`,`Gamma`,`s`,`Expr_sort v`] mp_tac) >> simp[] >> disch_then (qspec_then `rho` mp_tac) >> simp[]) >>
  irule SetLib_mem_univ_of_mem_typeU >> simp[] >> metis_tac[interp_sort]
QED

(* Lean: Fragment.IndSpec.agree_M₁FN  InstallNest.lean:387 *)
Theorem IndSpec_agree_M1FN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !M FF. AgreeOn env M (IndSpec_M1F L SS M FF)
Proof
  rpt strip_tac >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  rw[AgreeOn_def, IndSpec_M1F_def] >> IF_CASES_TAC >> gvs[]
QED

(* Lean: Fragment.IndSpec.readerFN  InstallNest.lean:396 *)
Theorem IndSpec_readerFN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_OkN lo SS N env ==> !M FF. (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  !phi. IndSpec_Reader L SS env M phi FF (IndSpec_M1F L SS M FF) phi
Proof
  rpt strip_tac >> simp[IndSpec_Reader_def, IndSpec_M1F_def] >>
  metis_tac[IndSpec_agree_M1FN]
QED

(* Lean: Fragment.IndSpec.type_ok_indFN  InstallNest.lean:405 *)
Theorem IndSpec_type_ok_indFN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==>
  (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
  WellDenoted L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
  SetLib_IsTy L (interp L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
  L.Mem (IndSpec_M1F L SS M FF SS.toIndBase.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))
Proof
  simp[IndSpec_indInfo_def] >> rpt strip_tac
  >~ [`WellDenoted _ _ _ _ _`] >-
    (`SetLib L` by metis_tac[installNest_setLib] >>
     simp[WellDenoted_instL] >>
     `?TT. Infer lo env [] (IndSpec_indType SS) TT` by (qpat_x_assum `IndSpec_OkN _ _ _ _` (strip_assume_tac o REWRITE_RULE[IndSpec_OkN_def]) >> metis_tac[]) >>
     `AgreeOn env M (IndSpec_M1F L SS M FF)` by metis_tac[IndSpec_agree_M1FN] >>
     `EnvModel L env (IndSpec_M1F L SS M FF)` by
       metis_tac[EnvModel_transport, BlockModel_def, AgreeOn_def] >>
     `Sat L (IndSpec_M1F L SS M FF) (Level_substVal phi SS.toIndBase.lparams ls) [] rho` by simp[Sat_nil] >>
     metis_tac[installNest_infer])
  >~ [`SetLib_IsTy _ _`] >-
    (`SetLib L` by metis_tac[installNest_setLib] >> simp[interp_instL, IndSpec_IsTy_indType])
  >> `SetLib L` by metis_tac[installNest_setLib]
  >> `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped]
  >> `MAP (Level_substVal phi SS.toIndBase.lparams ls) SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
       metis_tac[IndSpec_lparams_map_substValN]
  >> simp[interp_instL, IndSpec_M1F_def]
  >> qpat_x_assum `MAP _ _ = MAP _ _` (ONCE_REWRITE_TAC o single o GSYM)
  >> irule IndSpec_Reader_famSet_mem
  >> metis_tac[IndSpec_readerFN]
QED

Theorem installNest_scoped_ctor:
  Env_Scoped env /\ Env_findQ env c = SOME ci /\
  ci.kind = ConstKind_recursor nP nM nMin nI rules /\ MEM rl rules ==>
  IS_SOME (Env_findQ env rl.ctor)
Proof
  rw[Env_Scoped_def] >> res_tac
QED

Theorem installNest_indInfo_kind:
  (IndSpec_indInfo SS).kind = ConstKind_induct (IndSpec_nP SS) (IndSpec_nI SS)
    (MAP (\c. c.name) SS.toIndBase.ctors) SS
Proof
  simp[IndSpec_indInfo_def]
QED

(* Lean: Fragment.IndSpec.mIndFN  InstallNest.lean:424 *)
Theorem IndSpec_mIndFN:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==>
  (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  EnvModel L (IndSpec_envInd SS env) (IndSpec_M1F L SS M FF)
Proof
  rpt strip_tac >>
  `AgreeOn env M (IndSpec_M1F L SS M FF)` by metis_tac[IndSpec_agree_M1FN] >>
  `EnvModel L env (IndSpec_M1F L SS M FF)` by
    metis_tac[EnvModel_transport, BlockModel_def, AgreeOn_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndFibLaw L (IndSpec_M1F L SS M FF) SS.toIndBase.name (IndSpec_indInfo SS) (IndSpec_nP SS) (IndSpec_nI SS) SS` by
    (irule IndSpec_indFib_of_readers >> metis_tac[IndSpec_readerFN]) >>
  `!phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
     WellDenoted L (IndSpec_M1F L SS M FF) phi rho
       (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
     SetLib_IsTy L (interp L (IndSpec_M1F L SS M FF) phi rho
       (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
     L.Mem (IndSpec_M1F L SS M FF SS.toIndBase.name (MAP (Level_eval phi) ls))
       (interp L (IndSpec_M1F L SS M FF) phi rho
         (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))` by
    (rpt gen_tac >> strip_tac >> irule IndSpec_type_ok_indFN >> metis_tac[]) >>
  qpat_x_assum `EnvModel _ _ _` (strip_assume_tac o REWRITE_RULE[EnvModel_def, FORALL_AND_THM, IMP_CONJ_THM]) >>
  rw[EnvModel_def, IndSpec_envInd_findQ] >> gvs[AllCaseEqs(), installNest_indInfo_kind] >>
  TRY (fs[ConstInfo_valueQ_def, installNest_indInfo_kind, ConstKind_valueQ_def] >> NO_TAC) >>
  TRY (qpat_assum `rl.ctor = SS.toIndBase.name` (K ALL_TAC) >>
    `IS_SOME (Env_findQ env rl.ctor)` by (irule installNest_scoped_ctor >> metis_tac[]) >>
    qpat_x_assum `IS_SOME (Env_findQ env rl.ctor)` mp_tac >> asm_rewrite_tac[optionTheory.IS_SOME_DEF] >> NO_TAC) >>
  FIRST [qpat_assum `ConstInfo_valueQ ci = SOME v` (K ALL_TAC) >>
         qpat_assum `!c ci v. Env_findQ env c = SOME ci ==> ConstInfo_valueQ ci = SOME v ==> !phi rho ls. _`
           (qspecl_then [`c`,`ci`,`v`] mp_tac),
         qpat_assum `!c ci. Env_findQ env c = SOME ci ==> !phi rho ls. _`
           (qspecl_then [`c`,`ci`] mp_tac)] >>
  simp[] >> disch_then (qspecl_then [`phi`,`rho`,`ls`] mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.mIndFN_M  InstallNest.lean:501 *)
Theorem IndSpec_mIndFN_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> BlockModel L env M ==> IndSpec_OkN lo SS N env ==> !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==>
  (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  IndSpec_M1F L SS M FF = IndSpec_M1F L SS M FF
Proof
  simp[]
QED

(* Lean: Fragment.IndSpec.wd_ctorTypeN_of  InstallNest.lean:507 *)
Theorem IndSpec_wd_ctorTypeN_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_OkN lo SS N env ==> EnvModel L (IndSpec_envInd SS env) MX ==> !c. MEM c SS.toIndBase.ctors ==> !phi rho. WellDenoted L MX phi rho (IndSpec_ctorType SS c)
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[installNest_setLib] >>
  `?TT. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT` by
    (qpat_x_assum `IndSpec_OkN _ _ _ _` (strip_assume_tac o REWRITE_RULE[IndSpec_OkN_def]) >>
     qpat_x_assum `!c. MEM c SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >> simp[] >> metis_tac[]) >>
  `Sat L MX phi [] rho` by simp[Sat_nil] >>
  metis_tac[installNest_infer]
QED

(* Lean: Fragment.IndSpec.oneFamF_typeU  InstallNest.lean:515 *)
Theorem IndSpec_oneFamF_typeU:
  IndLib (L : 'V lib) ==> !ls' (ps : 'V list) (iss : 'V list). L.Mem (IndSpec_oneSet L SS ls') (SetLib_typeU L (IndSpec_u0 SS ls'))
Proof
  simp[IndSpec_oneSet_mem_typeU]
QED

(* Lean: Fragment.IndSpec.oneFamF_adm  InstallNest.lean:521 *)
Theorem IndSpec_oneFamF_adm:
  IndLib (L : 'V lib) ==> !ls' (ps : 'V list) (iss : 'V list). IndSpec_adm L SS ls' (IndSpec_oneSet L SS ls') = IndSpec_oneSet L SS ls'
Proof
  simp[IndSpec_adm_oneSet]
QED
