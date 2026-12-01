Theory Frag_InstallInd_5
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4

(* Lean: Fragment.IndSpec.m₃  InstallInd.lean:549 *)
Theorem IndSpec_m3:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  EnvModel L env (IndSpec_M3 L SS M)
Proof
  rpt strip_tac >>
  `AgreeOn env M (IndSpec_M3 L SS M)` by metis_tac[IndSpec_agree_M3] >>
  metis_tac[EnvModel_transport, AgreeOn_def]
QED

(* Lean: Fragment.IndSpec.m₃_M  InstallInd.lean:553 *)
Theorem IndSpec_m3_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  IndSpec_M3 L SS M = IndSpec_M3 L SS M
Proof
  simp[]
QED

Theorem install5_dom_bound:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  metis_tac[IndSpec_domsBounded_of]
QED

Theorem install5_wd_empty:
  SetLib (L : 'V lib) /\ LevelOracle lo /\ EnvModel L env M /\
  Infer lo env [] e TT ==> WellDenoted L M phi rho e
Proof
  rpt strip_tac >>
  `InferSem L env M phi [] e TT` by metis_tac[infer_sound] >>
  fs[InferSem_def, Sat_nil]
QED

Theorem install5_noRecDep:
  IndSpec_Scoped SS env ==> IndSpec_NoRecDep SS
Proof
  rw[IndSpec_Scoped_def, IndSpec_NoRecDep_def] >> metis_tac[]
QED

Theorem install5_fam_mem:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi ps iss. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  L.Mem (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps iss)
    (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))
Proof
  rpt strip_tac >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  irule IndSpec_Fam_mem_typeU >>
  metis_tac[install5_noRecDep, install5_dom_bound, IndSpec_contOk_of_plain]
QED

(* Lean: Fragment.IndSpec.type_ok_ind  InstallInd.lean:555 *)
Theorem IndSpec_type_ok_ind:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
  WellDenoted L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
  SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
  L.Mem (IndSpec_M3 L SS M SS.toIndBase.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))
Proof
  simp[IndSpec_indInfo_def] >> rpt (gen_tac ORELSE disch_tac) >> fs[] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[WellDenoted_instL, interp_instL] >>
  qabbrev_tac `ph = Level_substVal phi SS.toIndBase.lparams ls` >>
  `EnvModel L env (IndSpec_M3 L SS M)` by metis_tac[IndSpec_m3] >>
  `?TT. Infer lo env [] (IndSpec_indType SS) TT` by (fs[IndSpec_Ok_def] >> metis_tac[]) >>
  simp[IndSpec_IsTy_indType] >> conj_tac >- metis_tac[install5_wd_empty] >>
  `IndSpec_Reader L SS env M ph (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) ph` by
     metis_tac[IndSpec_reader3, IndSpec_Reader2_def] >>
  `MAP ph SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
     metis_tac[Abbr`ph`, IndSpec_lparams_map_substVal] >>
  `!xs. IndSpec_M3 L SS M SS.toIndBase.name xs = IndSpec_famSetF L SS M xs (IndSpec_Fam L SS M)` by
     fs[IndSpec_Reader_def] >>
  simp[] >> pop_assum kall_tac >>
  qpat_x_assum `MAP ph _ = _` (SUBST1_TAC o SYM) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  irule IndSpec_Reader_famSet_mem >> simp[] >>
  conj_tac >- metis_tac[install5_fam_mem] >> qexists_tac `env` >> simp[]
QED

Theorem install5_stored_ctor:
  Env_Scoped env ==> Env_findQ env c = SOME ci ==>
  ci.kind = ConstKind_recursor np nm nmin ni rules ==> MEM rl rules ==>
  IS_SOME (Env_findQ env rl.ctor)
Proof
  rw[Env_Scoped_def] >> metis_tac[]
QED

Theorem install5_old_rec:
  Env_findQ (IndSpec_envInd SS env) c = SOME ci ==>
  ci.kind = ConstKind_recursor np nm nmin ni rules ==> Env_findQ env c = SOME ci
Proof
  rw[IndSpec_envInd_findQ] >> gvs[IndSpec_indInfo_def]
QED

(* Lean: Fragment.IndSpec.mInd  InstallInd.lean:577 *)
Theorem IndSpec_mInd:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  EnvModel L (IndSpec_envInd SS env) (IndSpec_M3 L SS M)
Proof
  rpt strip_tac >>
  `EnvModel L env (IndSpec_M3 L SS M)` by metis_tac[IndSpec_m3] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndFibLaw L (IndSpec_M3 L SS M) SS.toIndBase.name (IndSpec_indInfo SS) (IndSpec_nP SS) (IndSpec_nI SS) SS` by
    (irule IndSpec_indFib_of_readers >> simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`, `M`, `env`] >> simp[] >>
     rpt conj_tac
     >- metis_tac[install5_fam_mem]
     >- (drule_all IndSpec_reader3 >> simp[IndSpec_Reader2_def]) >>
     metis_tac[IndSpec_Ok_scoped]) >>
  `!c ci np nm nmin ni rules rl. Env_findQ env c = SOME ci ==>
     ci.kind = ConstKind_recursor np nm nmin ni rules ==> MEM rl rules ==>
     rl.ctor <> SS.toIndBase.name` by
    metis_tac[install5_stored_ctor, IS_SOME_DEF] >>
  qpat_x_assum `EnvModel L env (IndSpec_M3 L SS M)` mp_tac >>
  simp[EnvModel_def] >> strip_tac >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[IndSpec_envInd_findQ, AllCaseEqs()] >>
  TRY (gvs[IndSpec_indInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >> NO_TAC) >>
  TRY (metis_tac[IndSpec_type_ok_ind, IndSpec_indInfo_def] >> NO_TAC) >>
  gvs[IndSpec_indInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.wd_ctorType  InstallInd.lean:656 *)
Theorem IndSpec_wd_ctorType:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !c. MEM c SS.toIndBase.ctors ==>
  !phi rho. WellDenoted L (IndSpec_M3 L SS M) phi rho (IndSpec_ctorType SS c)
Proof
  metis_tac[IndSpec_mInd, IndSpec_wd_ctorType_of]
QED

(* Lean: Fragment.IndSpec.ty_ctorType  InstallInd.lean:661 *)
Theorem IndSpec_ty_ctorType:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !c. MEM c SS.toIndBase.ctors ==>
  !phi rho. SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi rho (IndSpec_ctorType SS c))
Proof
  metis_tac[IndSpec_mInd, IndSpec_ty_ctorType_of]
QED

(* Lean: Fragment.IndSpec.univ_of_sort  InstallInd.lean:666 *)
Theorem IndSpec_univ_of_sort:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  Infer lo (IndSpec_envInd SS env) Gamma AA s ==> Red lo (IndSpec_envInd SS env) Gamma s (Expr_sort v) ==> !phi rho.
  Sat L (IndSpec_M3 L SS M) phi Gamma rho ==> L.Mem (interp L (IndSpec_M3 L SS M) phi rho AA) (L.univv (Level_eval phi v))
Proof
  metis_tac[IndSpec_mInd, IndSpec_univ_of_sort_of]
QED

(* Lean: Fragment.IndSpec.eq_pt_of_mem_piCtx_pt  InstallInd.lean:676 *)
Theorem IndSpec_eq_pt_of_mem_piCtx_pt:
  IndLib (L : 'V lib) ==> (!rho' y. L.Mem y (GG rho') ==> y = L.pt) ==>
  !x. L.Mem x (piCtx L M' phi rho Gamma GG) ==> x = L.pt
Proof
  strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qid_spec_tac `GG` >> qid_spec_tac `Gamma` >> Induct
  >- (simp[piCtx_nil] >> metis_tac[]) >>
  simp[piCtx_cons] >> rpt strip_tac >>
  first_x_assum
    (qspec_then `(\r. SetLib_piV L (interp L M' phi r h) (\a. GG (cons a r)))` mp_tac) >>
  impl_tac >- (rpt strip_tac >> irule SetLib_eq_pt_of_mem_piV >> simp[] >>
    qexistsl_tac [`interp L M' phi rho' h`, `\a. GG (cons a rho')`] >> simp[] >> metis_tac[]) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.ordinary_univ  InstallInd.lean:687 *)
Theorem IndSpec_ordinary_univ:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi (rho : num -> 'V) ps. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  !c. MEM c SS.toIndBase.ctors ==> !fs. IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs ==>
  !k AA. oEL (LENGTH c.fields - 1 - k) c.fields = SOME (Field_ordinary AA) ==>
  k < LENGTH c.fields ==>
  ?v. IndSpec_FieldBound lo SS v /\ IndSpec_SubsingletonField lo SS v (LENGTH c.fields - 1 - k) c.idx /\
      L.Mem (interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList (IndSpec_earlier fs k) (envP L ps)) AA)
        (L.univv (Level_eval phi v))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phi` by
    metis_tac[IndSpec_reader3, IndSpec_Reader2_def] >>
  `IndSpec_Scoped SS env` by (fs[IndSpec_Ok_def] >> metis_tac[]) >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    (qpat_x_assum `IndSpec_Scoped SS env` mp_tac >> simp[IndSpec_Scoped_def] >> metis_tac[]) >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of_plain] >>
  `WellDenoted L (IndSpec_M3 L SS M) phi rho (IndSpec_ctorType SS c)` by metis_tac[IndSpec_wd_ctorType] >>
  `CtxWD L (IndSpec_M3 L SS M) phi rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
    (qpat_x_assum `WellDenoted L _ phi rho _` mp_tac >> simp[IndSpec_ctorType_def, WellDenoted_mkPis]) >>
  qabbrev_tac `MX = IndSpec_M3 L SS M` >>
  qabbrev_tac `fields = IndSpec_fieldCtx SS c.fields` >>
  `CtxWD L MX phi rho SS.toIndBase.params /\
     (!ws. FitsVals L MX phi rho SS.toIndBase.params ws ==> CtxWD L MX phi (consList ws rho) fields)` by
    metis_tac[IndSpec_CtxWD_append'] >>
  `FitsVals L MX phi rho SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params] >>
  `CtxWD L MX phi (consList ps rho) fields` by metis_tac[] >>
  `FitsVals L MX phi (consList ps rho) fields fs` by
    (qunabbrev_tac `fields` >> metis_tac[IndSpec_Reader_fits_fieldCtx]) >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  qabbrev_tac `ii = LENGTH c.fields - 1 - k` >>
  `LENGTH c.fields - 1 - ii = k /\ ii + 1 = LENGTH c.fields - k` by
    (qunabbrev_tac `ii` >> decide_tac) >>
  `oEL ii fields = SOME AA` by
    (qunabbrev_tac `fields` >> simp[IndSpec_fieldCtx_getElemQ, IndSpec_fieldDom_def]) >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k) AA` by
    (first_x_assum (qspecl_then [`ii`,`Field_ordinary AA`] mp_tac) >> simp[IndSpec_fieldScoped_def]) >>
  `IndSpec_earlier fs k = DROP (ii + 1) fs` by simp[IndSpec_earlier_def] >>
  `LENGTH (IndSpec_earlier fs k) = k` by (simp[IndSpec_earlier_def, LENGTH_DROP] >> decide_tac) >>
  `FitsVals L MX phi (consList ps rho) (DROP (ii + 1) fields) (IndSpec_earlier fs k)` by
    metis_tac[IndSpec_FitsVals_drop] >>
  `LENGTH (DROP (ii + 1) fields) = k` by
    metis_tac[FitsVals_length] >>
  `Sat L MX phi (DROP (ii + 1) fields ++ SS.toIndBase.params) (consList (IndSpec_earlier fs k ++ ps) rho)` by
    (irule Sat_of_fits >> simp[] >> conj_tac
     >- (irule IndSpec_CtxWD_append_of >> simp[] >> metis_tac[CtxWD_drop]) >>
     fs[FitsVals_append] >> metis_tac[]) >>
  `?s v. Infer lo (IndSpec_envInd SS env) (DROP (ii + 1) fields ++ SS.toIndBase.params) AA s /\
    Red lo (IndSpec_envInd SS env) (DROP (ii + 1) fields ++ SS.toIndBase.params) s (Expr_sort v) /\
    IndSpec_FieldBound lo SS v /\ IndSpec_SubsingletonField lo SS v ii c.idx` by
    (qunabbrev_tac `fields` >> fs[IndSpec_Ok_def] >> metis_tac[]) >>
  qexists_tac `v` >> simp[] >>
  `L.Mem (interp L MX phi (consList (IndSpec_earlier fs k) (consList ps rho)) AA) (L.univv (Level_eval phi v))` by
    (simp[GSYM consList_append] >> metis_tac[Abbr`MX`, IndSpec_univ_of_sort]) >>
  `interp L MX phi (consList (IndSpec_earlier fs k) (consList ps rho)) AA =
   interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList (IndSpec_earlier fs k) (envP L ps)) AA` by
    (irule IndSpec_Reader_read >> simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`,`env`,`IndSpec_nP SS + k`] >> simp[] >> decide_tac) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.uniq_of  InstallInd.lean:733 *)
Theorem IndSpec_uniq_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi. IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==> SS.toIndBase.large ==> IndSpec_Uniq L SS M (MAP phi SS.toIndBase.lparams)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qabbrev_tac `ls = MAP phi SS.toIndBase.lparams` >>
  `~IndSpec_NeverProp lo SS` by
    (strip_tac >>
     qpat_x_assum `LevelOracle lo` (strip_assume_tac o REWRITE_RULE [LevelOracle_def]) >>
     qpat_x_assum `!a b. lo.le a b <=> _`
       (qspecl_then [`Level_succ Level_zero`,`SS.toIndBase.sort`] mp_tac) >>
     simp[GSYM IndSpec_NeverProp_def, Level_eval_def] >>
     qexists_tac `IndSpec_psi SS ls` >> fs[IndSpec_z_def, IndSpec_u0_def]) >>
  irule IndSpec_uniq_of_subsingleton >> simp[IndSpec_Subsingleton_def] >>
  `LENGTH SS.toIndBase.ctors <= 1` by (fs[IndSpec_Ok_def] >> metis_tac[]) >> simp[] >>
  rpt strip_tac >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  qabbrev_tac `ii = LENGTH c.fields - 1 - k` >>
  `?f. oEL ii c.fields = SOME f` by
    (`ii < LENGTH c.fields` by (qunabbrev_tac `ii` >> decide_tac) >> simp[oEL_THM]) >>
  `L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_earlier fs k) f)` by
    (qunabbrev_tac `ii` >> metis_tac[IndSpec_FitsFields_get]) >>
  Cases_on `f` >| [
    `?v. IndSpec_FieldBound lo SS v /\ IndSpec_SubsingletonField lo SS v ii c.idx /\
         L.Mem (interp L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) E) (L.univv (Level_eval phi v))` by
      (qunabbrev_tac `ls` >> qunabbrev_tac `ii` >> drule_all IndSpec_ordinary_univ >> simp[]) >>
    `lo.eq v Level_zero \/ MEM (Expr_bvar ii) c.idx` by fs[IndSpec_SubsingletonField_def] >>
    qunabbrev_tac `ii` >> fs[SUB_RIGHT_SUB, ADD_COMM] >> disj1_tac >>
    `Level_eval phi v = 0` by
      (qpat_x_assum `LevelOracle lo` (strip_assume_tac o REWRITE_RULE [LevelOracle_def]) >>
       qpat_x_assum `!a b. lo.eq a b <=> _` (qspecl_then [`v`,`Level_zero`] mp_tac) >>
       simp[Level_eval_def] >> disch_then (qspec_then `phi` ACCEPT_TAC)) >>
    fs[IndSpec_fieldSet_def] >> metis_tac[SetLib_eq_pt_of_mem_univ_zero],
    disj1_tac >> fs[IndSpec_fieldSet_def] >> irule IndSpec_eq_pt_of_mem_piCtx_pt >>
    simp[] >> qexistsl_tac [`\r. IndSpec_reflBody L SS ls l
       (IndSpec_Fam L SS M ls ps (IndSpec_idxVals L SS M ls r l0))`, `l`, `M`,
       `IndSpec_psi SS ls`, `consList (IndSpec_earlier fs k) (envP L ps)`] >> simp[] >>
    rpt strip_tac >>
    qabbrev_tac `XX = IndSpec_Fam L SS M ls ps (IndSpec_idxVals L SS M ls rho' l0)` >>
    `L.Mem XX (L.univv 0)` by
      (qunabbrev_tac `XX` >> metis_tac[IndSpec_fibre_mem_univ_zero, IndSpec_Fam_inUniv]) >>
    `SetLib_Sub L (IndSpec_reflBody L SS ls l XX) XX` by simp[IndSpec_reflBody_sub] >>
    fs[SetLib_Sub_def] >> metis_tac[SetLib_eq_pt_of_mem_univ_zero],
    `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
    `IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - ii) Field_container` by
      (fs[IndSpec_Scoped_def] >> metis_tac[]) >> gvs[IndSpec_fieldScoped_def, IS_SOME_DEF]
  ]
QED

(* Lean: Fragment.IndSpec.noRecDep  InstallInd.lean:776 *)
Theorem IndSpec_noRecDep:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> IndSpec_NoRecDep SS
Proof
  metis_tac[install5_noRecDep, IndSpec_Ok_def]
QED

(* Lean: Fragment.IndSpec.type_ok_ctor  InstallInd.lean:779 *)
Theorem IndSpec_type_ok_ctor:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !j c. oEL j SS.toIndBase.ctors = SOME c ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_ctorInfo SS c).lparams ==>
  WellDenoted L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type) /\
  SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type)) /\
  L.Mem (IndSpec_M3 L SS M c.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_ctorInfo SS c).lparams ls (IndSpec_ctorInfo SS c).type))
Proof
  simp[IndSpec_ctorInfo_def] >> rpt (gen_tac ORELSE disch_tac) >> fs[] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[WellDenoted_instL, interp_instL] >>
  qabbrev_tac `ph = Level_substVal phi SS.toIndBase.lparams ls` >>
  `MEM c SS.toIndBase.ctors` by (fs[oEL_EQ_EL] >> metis_tac[MEM_EL]) >>
  `WellDenoted L (IndSpec_M3 L SS M) ph rho (IndSpec_ctorType SS c)` by
    metis_tac[IndSpec_wd_ctorType] >>
  `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) ph rho (IndSpec_ctorType SS c))` by
    metis_tac[IndSpec_ty_ctorType] >> simp[] >>
  `IndSpec_Reader2 L env SS M ph (IndSpec_M3 L SS M) ph` by metis_tac[IndSpec_reader3] >>
  `MAP ph SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
    metis_tac[Abbr`ph`, IndSpec_lparams_map_substVal] >>
  `!xs. IndSpec_M3 L SS M c.name xs = IndSpec_ctorSet L SS M xs j c` by
    (fs[IndSpec_Reader2_def] >> metis_tac[]) >>
  simp[] >> qpat_x_assum `MAP ph _ = _` (SUBST1_TAC o SYM) >>
  `IndSpec_Scoped SS env` by (fs[IndSpec_Ok_def] >> metis_tac[]) >>
  `IndSpec_NoRecDep SS` by metis_tac[install5_noRecDep] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_NestFit L SS M ph` by metis_tac[IndSpec_NestFit_of_plain] >>
  irule IndSpec_Reader2_ctorSet_mem >> simp[] >> rpt conj_tac
  >- metis_tac[IndSpec_contOk_of_plain]
  >- metis_tac[install5_dom_bound] >> qexists_tac `env` >> simp[]
QED

Theorem install5_stored_not_new_ctor:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> Env_Scoped env ==>
  Env_findQ (IndSpec_envInd SS env) c = SOME ci ==>
  ci.kind = ConstKind_recursor np nm nmin ni rules ==> MEM rl rules ==>
  IndSpec_ctorOfQ SS rl.ctor = NONE
Proof
  rpt strip_tac >> irule IndSpec_ctorOfQ_none >> rpt strip_tac >>
  `Env_findQ env c = SOME ci` by metis_tac[install5_old_rec] >>
  `IS_SOME (Env_findQ env rl.ctor)` by metis_tac[install5_stored_ctor] >>
  `MEM rl.ctor (MAP (\x. x.name) SS.toIndBase.ctors)` by metis_tac[MEM_MAP] >>
  `Env_findQ env rl.ctor = NONE` by metis_tac[IndSpec_Ok_fresh, MEM] >> fs[]
QED

(* Lean: Fragment.IndSpec.mCtors  InstallInd.lean:799 *)
Theorem IndSpec_mCtors:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3 L SS M)
Proof
  rpt strip_tac >>
  `EnvModel L (IndSpec_envInd SS env) (IndSpec_M3 L SS M)` by metis_tac[IndSpec_mInd] >>
  `ALL_DISTINCT (MAP (\x. x.name) SS.toIndBase.ctors)` by metis_tac[IndSpec_Ok_nodup_ctors] >>
  qpat_x_assum `EnvModel L (IndSpec_envInd SS env) (IndSpec_M3 L SS M)` mp_tac >>
  simp[EnvModel_def, IndSpec_envCtors_findQ] >> strip_tac >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  TRY (gvs[IndSpec_ctorInfo_def, ConstInfo_valueQ_def, ConstKind_valueQ_def] >> NO_TAC) >>
  TRY (imp_res_tac install5_stored_not_new_ctor >> fs[] >> NO_TAC) >>
  TRY (qpat_x_assum `IndSpec_ctorOfQ SS _ = SOME _`
          (strip_assume_tac o MATCH_MP IndSpec_ctorOfQ_some) >>
       gvs[] >> drule_all IndSpec_type_ok_ctor >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.mCtors_M  InstallInd.lean:909 *)
Theorem IndSpec_mCtors_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  IndSpec_M3 L SS M = IndSpec_M3 L SS M
Proof
  simp[]
QED

(* Lean: Fragment.IndSpec.wd_recType  InstallInd.lean:911 *)
Theorem IndSpec_wd_recType:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi rho. WellDenoted L (IndSpec_M3 L SS M) phi rho (IndSpec_recType SS)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3 L SS M)` by metis_tac[IndSpec_mCtors] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_recType SS) TT` by (fs[IndSpec_Ok_def] >> metis_tac[]) >>
  metis_tac[install5_wd_empty]
QED

(* Lean: Fragment.IndSpec.wd_ruleType  InstallInd.lean:917 *)
Theorem IndSpec_wd_ruleType:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !c. MEM c SS.toIndBase.ctors ==>
  !phi rho. WellDenoted L (IndSpec_M3 L SS M) phi rho (IndSpec_ruleType SS c)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3 L SS M)` by metis_tac[IndSpec_mCtors] >>
  `?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleType SS c) TT` by (fs[IndSpec_Ok_def] >> metis_tac[]) >>
  metis_tac[install5_wd_empty]
QED

(* Lean: Fragment.IndSpec.large_of_q_false  InstallInd.lean:927 *)
Theorem IndSpec_large_of_q_false:
  ~IndSpec_qv SS phi' ==> SS.toIndBase.large
Proof
  Cases_on `SS.toIndBase.large` >> simp[IndSpec_q_holds, IndSpec_ell_def, Level_eval_def]
QED
