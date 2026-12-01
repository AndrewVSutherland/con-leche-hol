Theory Frag_Holds_1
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
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_Modular_1 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4
  Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3
  Frag_IndRec_1 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2
  Frag_NestSem_3 Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2
  Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1
  Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1
  Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7
  Frag_NestRead_8 Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5
  Frag_InstallInd_6 Frag_NestScope_1 Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_IotaRead_1 Frag_IotaRead_2 Frag_IotaRead_3
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17
  Frag_NestIota_18 Frag_NestIota_19 Frag_NestInstall_1 Frag_NestIotaRead_1 Frag_NestIotaRead_2
  Frag_NestIotaRead_3 Frag_NestIotaRead_4

(* Lean: Fragment.Holds  Holds.lean:38 *)
Definition Holds_def:
  Holds (L : 'V lib) EE M <=>
    !n ci. Env_findQ EE n = SOME ci ==> ModelOf L M n ci
End

(* Lean: Fragment.Holds.empty  Holds.lean:42 *)
Theorem Holds_empty:
  IndLib L ==> !M. Holds L Env_empty M
Proof
  simp[Holds_def, Env_findQ_def, Env_empty_def]
QED

(* Lean: Fragment.consts_piBodyV  Holds.lean:52 *)
Theorem consts_piBodyV:
  !rho TT vs B rho'. piBodyV rho TT vs = SOME (B,rho') ==>
    !c. MEM c (Expr_consts B) ==> MEM c (Expr_consts TT)
Proof
  metis_tac[piBodyV_consts]
QED

(* Lean: Fragment.consts_conclV  Holds.lean:67 *)
Theorem consts_conclV:
  IndLib L ==> !rho TT c. MEM c (Expr_consts (FST (conclV L rho TT))) ==>
    MEM c (Expr_consts TT)
Proof
  strip_tac >> rpt gen_tac >> qid_spec_tac `c` >> qid_spec_tac `rho` >> qid_spec_tac `TT` >>
  Induct_on `TT` >> simp[conclV_def, Expr_consts_def, MEM_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.consts_args  Holds.lean:78 *)
Theorem consts_args:
  !e a. MEM a (Expr_args e) ==>
    !c. MEM c (Expr_consts a) ==> MEM c (Expr_consts e)
Proof
  Induct_on `e` >> simp[Expr_args_def, Expr_consts_def, MEM_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.TeleFitV_consts  Holds.lean:93 *)
Theorem TeleFitV_consts:
  IndLib L ==> !M M' phi TT.
    (!c. MEM c (Expr_consts TT) ==> !ls. M c ls = M' c ls) ==>
    !rho vs. TeleFitV L M phi rho TT vs <=> TeleFitV L M' phi rho TT vs
Proof
  metis_tac[TeleFitV_congr_model]
QED

Theorem Holds_rule_congr[local]:
  IndLib L ==>
  (!c. MEM c (Expr_consts TT) ==> !ls. M c ls = M' c ls) ==>
  (!c. MEM c (Expr_consts rl.rhs) ==> !ls. M c ls = M' c ls) ==>
  RuleHolds L M phi r TT beforeN i rl ==>
  RuleHolds L M' phi r TT beforeN i rl
Proof
  rw[RuleHolds_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!c. MEM c (Expr_consts D) ==> !ls. M c ls = M' c ls` by
    (qpat_x_assum `piBodyV _ TT _ = SOME _` (mp_tac o MATCH_MP consts_piBodyV) >>
     simp[Expr_consts_def, MEM_APPEND] >> metis_tac[]) >>
  `!a. MEM a (Expr_args CC) ==> !c. MEM c (Expr_consts a) ==>
       !ls. M c ls = M' c ls` by
    (rpt strip_tac >>
     `CC = FST (conclV L (SND p) (FST p))` by metis_tac[FST] >>
     `MEM c (Expr_consts (FST (conclV L (SND p) (FST p))))` by
       metis_tac[consts_args] >>
     `MEM c (Expr_consts (FST p))` by metis_tac[consts_conclV] >>
     `piBodyV rhoq D ys = SOME (FST p,SND p)` by simp[] >>
     metis_tac[consts_piBodyV]) >>
  `TeleFitV L M phi (base L) TT xs /\ TeleFitV L M phi rhoq D ys` by
    metis_tac[TeleFitV_consts] >>
  `interp L M phi (base L) rl.rhs = interp L M' phi (base L) rl.rhs` by
    (irule interp_consts >> simp[]) >>
  `MAP (interp L M phi rhoc) (Expr_args CC) =
   MAP (interp L M' phi rhoc) (Expr_args CC)` by
    (irule MAP_CONG >> simp[] >> rpt strip_tac >> irule interp_consts >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!mot q. _` (qspecl_then [`mot`,`q`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`xs`,`ys`,`D`,`B`,`CC`,`rhoq`,`rhoc`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> simp[]
QED

(* Lean: Fragment.ModelOf.congr  Holds.lean:111 *)
Theorem ModelOf_congr:
  IndLib L ==> !M M' n ci.
    (!ls. M n ls = M' n ls) ==>
    (!c. MEM c (Expr_consts ci.type) ==> !ls. M c ls = M' c ls) ==>
    (!v. ConstInfo_valueQ ci = SOME v ==>
      !c. MEM c (Expr_consts v) ==> !ls. M c ls = M' c ls) ==>
    (!nP nM nMin nI rules. ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
      !rl. MEM rl rules ==> !c. MEM c (Expr_consts rl.rhs) ==>
      !ls. M c ls = M' c ls) ==>
    ModelOf L M n ci ==> ModelOf L M' n ci
Proof
  rw[ModelOf_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qpat_x_assum `!vals. LENGTH vals = LENGTH ci.lparams ==> _`
    (qspec_then `vals` mp_tac) >> simp[] >> strip_tac
  >- (`interp L M (valOf ci.lparams vals) (base L) ci.type =
       interp L M' (valOf ci.lparams vals) (base L) ci.type` by
        (irule interp_consts >> simp[]) >> metis_tac[]) >>
  Cases_on `ci.kind` >> fs[]
  >- (rename1 `ci.kind = ConstKind_defn vv` >>
      `ConstInfo_valueQ ci = SOME vv` by
        simp[ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
      irule interp_consts >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> rename1 `oEL i rules = SOME rl` >>
  `MEM rl rules` by (fs[oEL_EQ_EL] >> metis_tac[EL_MEM]) >>
  irule Holds_rule_congr >> simp[] >> qexists_tac `M` >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.ModelOf.congr_env  Holds.lean:147 *)
Theorem ModelOf_congr_env:
  IndLib L ==> !M M' EE. Env_Scoped EE ==>
    !n ci. Env_findQ EE n = SOME ci ==> AgreeOn EE M M' ==>
      ModelOf L M n ci ==> ModelOf L M' n ci
Proof
  rw[] >> irule ModelOf_congr >> simp[] >> qexists_tac `M` >>
  qpat_x_assum `Env_Scoped EE` (mp_tac o REWRITE_RULE [Env_Scoped_def]) >>
  disch_then (qspecl_then [`n`,`ci`] mp_tac) >>
  simp[Expr_Scoped_def] >> fs[AgreeOn_def] >> metis_tac[IS_SOME_DEF]
QED

(* Lean: Fragment.interp_type_ofNat  Holds.lean:164 *)
Theorem interp_type_ofNat:
  IndLib L ==> !M ps vals. LENGTH vals = LENGTH ps ==>
    !rho e. interp L M (valOf ps vals) rho (Expr_instL ps (MAP Level_ofNat vals) e) =
      interp L M (valOf ps vals) rho e
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[interp_instL, Level_substVal_ofNat]
QED

(* Lean: Fragment.EnvModel.modelOf_mem  Holds.lean:171 *)
Theorem EnvModel_modelOf_mem:
  IndLib L ==> !EE M. EnvModel L EE M ==> !n ci. Env_findQ EE n = SOME ci ==>
    !vals. LENGTH vals = LENGTH ci.lparams ==>
      L.Mem (M n vals) (interp L M (valOf ci.lparams vals) (base L) ci.type) /\
      (!v. ci.kind = ConstKind_defn v ==>
        M n vals = interp L M (valOf ci.lparams vals) (base L) v)
Proof
  rpt strip_tac >>
  qpat_x_assum `EnvModel L EE M` (strip_assume_tac o REWRITE_RULE [EnvModel_def])
  >- (qpat_x_assum `!c ci. Env_findQ EE c = SOME ci ==> !phi rho ls. _`
        (qspecl_then [`n`,`ci`] mp_tac) >>
      simp[] >>
      disch_then (qspecl_then [`valOf ci.lparams vals`,`base L`,`MAP Level_ofNat vals`] mp_tac) >>
      simp[Level_map_eval_ofNat, interp_type_ofNat]) >>
  `ConstInfo_valueQ ci = SOME v` by simp[ConstInfo_valueQ_def, ConstKind_valueQ_def] >>
  qpat_x_assum `!c ci v. Env_findQ EE c = SOME ci ==> ConstInfo_valueQ ci = SOME v ==> _`
    (qspecl_then [`n`,`ci`,`v`] mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`valOf ci.lparams vals`,`base L`,`MAP Level_ofNat vals`] mp_tac) >>
  simp[Level_map_eval_ofNat, interp_type_ofNat]
QED

(* Lean: Fragment.EnvModel.modelOf  Holds.lean:187 *)
Theorem EnvModel_modelOf:
  IndLib L ==> !EE M. EnvModel L EE M ==> !n ci. Env_findQ EE n = SOME ci ==>
    (!nP nM nMin nI rules. ci.kind <> ConstKind_recursor nP nM nMin nI rules) ==>
    ModelOf L M n ci
Proof
  rw[ModelOf_def] >> Cases_on `ci.kind` >> fs[] >> metis_tac[EnvModel_modelOf_mem]
QED

(* Lean: Fragment.Holds.apply  Holds.lean:206 *)
Theorem Holds_apply:
  IndLib L ==> !EE d. Env_Scoped EE ==> !M. Holds L EE M ==>
    !M'. AgreeOn EE M M' ==>
      (!n ci. ALOOKUP (Decl_stores d) n = SOME ci ==> ModelOf L M' n ci) ==>
      Holds L (Decl_apply d EE) M'
Proof
  rw[Holds_def] >>
  Cases_on `ALOOKUP (Decl_stores d) n` >-
   (`Env_findQ EE n = SOME ci` by
      fs[Env_findQ_def, Decl_apply_eq, ALOOKUP_APPEND] >>
    `ModelOf L M n ci` by metis_tac[] >>
    irule ModelOf_congr_env >>
    metis_tac[]) >>
  fs[Env_findQ_def, Decl_apply_eq, ALOOKUP_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.ind_stores_recursor  Holds.lean:223 *)
Theorem ind_stores_recursor:
  !SS n ci. MEM (n,ci) (Decl_stores (Decl_ind SS)) ==>
    !nP nM nMin nI rules. ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
      (SS.nest = NONE ==> n = SS.toIndBase.recName /\ ci = IndSpec_recInfo SS) /\
      (!N. SS.nest = SOME N ==>
        (n = SS.toIndBase.recName /\ ci = IndSpec_recInfoN SS N) \/
        (n = N.aux /\ ci = IndSpec_rec1Info SS N))
Proof
  rpt strip_tac >>
  `(IndSpec_envCtors SS Env_empty).consts =
    REVERSE (MAP (\c. (c.name, IndSpec_ctorInfo SS c)) SS.toIndBase.ctors) ++
      [(SS.toIndBase.name, IndSpec_indInfo SS)]` by
    (PURE_REWRITE_TAC [IndSpec_envCtors_def, IndSpec_envInd_def] >>
     `Env_add Env_empty SS.toIndBase.name (IndSpec_indInfo SS) =
      <|consts := [(SS.toIndBase.name, IndSpec_indInfo SS)]|>` by
        simp[Env_add_def, Env_empty_def] >>
     pop_assum SUBST1_TAC >> simp[IndSpec_foldl_add_empty]) >>
  qpat_x_assum `MEM _ (Decl_stores _)` mp_tac >>
  simp[Decl_stores_def, Decl_apply_def, IndSpec_install_def, IndSpec_installN_def,
       Env_add_def, MEM_APPEND, MEM_MAP] >>
  rw[] >> gvs[IndSpec_indInfo_def, IndSpec_ctorInfo_def]
QED

Theorem Holds_model_of_rules[local]:
  IndLib L ==> EnvModel L EE M ==> Env_findQ EE n = SOME ci ==>
  (!nP nM nMin nI rules. ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
     !vals. LENGTH vals = LENGTH ci.lparams ==> !i rl. oEL i rules = SOME rl ==>
       RuleHolds L M (valOf ci.lparams vals) (M n vals) ci.type (nP+nM+nMin) i rl) ==>
  ModelOf L M n ci
Proof
  rw[ModelOf_def] >> Cases_on `ci.kind` >> fs[] >> metis_tac[EnvModel_modelOf_mem]
QED

Theorem Holds_lookup_installed[local]:
  ALOOKUP (Decl_stores (Decl_ind SS)) n = SOME ci ==>
  Env_findQ (IndSpec_install SS env) n = SOME ci
Proof
  REWRITE_TAC [Env_findQ_def] >>
  ONCE_REWRITE_TAC [IndSpec_install_consts] >>
  simp[Decl_stores_def, Decl_apply_def, ALOOKUP_APPEND]
QED

(* Lean: Fragment.install_ind_holds  Holds.lean:244 *)
Theorem install_ind_holds:
  IndLib L /\ LevelOracle lo ==> !env SS. Env_Scoped env ==>
    !M. BlockModel L env M ==> IndOk lo env SS ==>
      ?M'. BlockModel L (IndSpec_install SS env) M' /\
        (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
        (!n ci. ALOOKUP (Decl_stores (Decl_ind SS)) n = SOME ci ==> ModelOf L M' n ci)
Proof
  rw[IndOk_def] >> Cases_on `SS.nest` >> fs[]
  >- (sg `?M'. BlockModel L (IndSpec_install SS env) M' /\
               (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
               M' = IndSpec_M3 L SS M`
      >- (irule install_ind' >> simp[] >> qexists_tac `lo` >> simp[]) >>
      qexists_tac `M'` >> fs[] >> rpt strip_tac >>
      irule Holds_model_of_rules >> simp[] >> reverse conj_tac
      >- (qexists_tac `IndSpec_install SS env` >>
          simp[Holds_lookup_installed] >> fs[BlockModel_def]) >>
      rpt strip_tac >>
      `MEM (n,ci) (Decl_stores (Decl_ind SS))` by metis_tac[ALOOKUP_MEM] >>
      `n = SS.toIndBase.recName /\ ci = IndSpec_recInfo SS` by
        metis_tac[ind_stores_recursor] >>
      gvs[IndSpec_recInfo_def] >>
      qmatch_goalsub_abbrev_tac `RuleHolds _ _ _ _ _ beforeN _ _` >>
      `beforeN = IndSpec_nP SS + 1 + IndSpec_n SS` by
        simp[Abbr`beforeN`, AC ADD_ASSOC ADD_COMM] >>
      pop_assum SUBST1_TAC >>
      irule IndSpec_rule_holds >> fs[BlockModel_def] >> metis_tac[]) >>
  rename1 `SS.nest = SOME N` >>
  sg `?M'. BlockModel L (IndSpec_install SS env) M' /\
           (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
           M' = IndSpec_M3N L SS M N`
  >- (irule install_nest >> simp[] >> qexists_tac `lo` >> simp[]) >>
  qexists_tac `M'` >> fs[] >> rpt strip_tac >>
  irule Holds_model_of_rules >> simp[] >> reverse conj_tac
  >- (qexists_tac `IndSpec_install SS env` >>
      simp[Holds_lookup_installed] >> fs[BlockModel_def]) >>
  rpt strip_tac >>
  `MEM (n,ci) (Decl_stores (Decl_ind SS))` by metis_tac[ALOOKUP_MEM] >>
  `n = SS.toIndBase.recName /\ ci = IndSpec_recInfoN SS N \/
   n = N.aux /\ ci = IndSpec_rec1Info SS N` by metis_tac[ind_stores_recursor] >>
  gvs[IndSpec_recInfoN_def, IndSpec_rec1Info_def] >>
  qmatch_goalsub_abbrev_tac `RuleHolds _ _ _ _ _ beforeN _ _` >>
  `beforeN = IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
    simp[Abbr`beforeN`, AC ADD_ASSOC ADD_COMM] >>
  pop_assum SUBST1_TAC
  >- (irule IndSpec_rule_holdsN >> simp[] >> metis_tac[]) >>
  irule IndSpec_rule_holds1 >> simp[] >> metis_tac[]
QED
