Theory Frag_BlockModel_3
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
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1 Frag_BlockModel_2

(* Lean: Fragment.IndSpec.Agree.famSet_eq  BlockModel.lean:340 *)
Theorem IndSpec_Agree_famSet_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_famSet L SS M ls = IndSpec_famSet L SS M' ls'
Proof
  rw[IndSpec_famSet_def,IndSpec_famSetF_def] >>
  irule lamCtx_congr2 >> simp[] >> conj_tac
  >- (`IndSpec_Fam L SS M ls = IndSpec_Fam L SS M' ls'` by
        metis_tac[IndSpec_Agree_Fam_eq] >> simp[]) >>
  irule IndSpec_Agree_ctxAgree >> simp[] >> qexists_tac `env` >>
  fs[MEM_APPEND] >> metis_tac[IndSpec_Agree_def,IndSpec_Scoped_params_in,IndSpec_Scoped_indices_in]
QED

(* Lean: Fragment.IndSpec.Agree.M₁_agree  BlockModel.lean:350 *)
Theorem IndSpec_Agree_M1_agree:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !c. c = SS.toIndBase.name \/ IS_SOME (Env_findQ env c) ==>
    !l. IndSpec_M1 L SS M c l = IndSpec_M1 L SS M' c l
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> disch_tac >> gen_tac >>
  Cases_on `c = SS.toIndBase.name` >>
  simp[IndSpec_M1_def,IndSpec_M1F_def,GSYM IndSpec_famSet_def]
  >- metis_tac[IndSpec_Agree_same,IndSpec_Agree_famSet_eq] >>
  fs[IndSpec_Agree_def,AgreeOn_def]
QED

(* Lean: Fragment.IndSpec.Agree.M₁_read  BlockModel.lean:361 *)
Theorem IndSpec_Agree_M1_read:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !e. (!c. MEM c (Expr_consts e) ==> c = SS.toIndBase.name \/ IS_SOME (Env_findQ env c)) ==>
    !rho. interp L (IndSpec_M1 L SS M) (IndSpec_psi SS ls) rho e =
          interp L (IndSpec_M1 L SS M') (IndSpec_psi SS ls') rho e
Proof
  rpt strip_tac >>
  `IndSpec_psi SS ls = IndSpec_psi SS ls'` by fs[IndSpec_Agree_def] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  irule interp_consts >> conj_tac
  >- (rpt strip_tac >>
      drule (MP_CANON IndSpec_Agree_M1_agree) >>
      disch_then (drule_then (qspecl_then [`c`,`ls''`] mp_tac)) >> simp[]) >>
  fs[IndLib_def,UnivLib_def]
QED

(* Lean: Fragment.IndSpec.consts_famAt  BlockModel.lean:369 *)
Theorem IndSpec_consts_famAt:
  (!e. MEM e es ==> !c. MEM c (Expr_consts e) ==> IS_SOME (Env_findQ env c)) ==>
  !c. MEM c (Expr_consts (IndSpec_famAt SS k es)) ==> c = SS.toIndBase.name \/ IS_SOME (Env_findQ env c)
Proof
  rw[IndSpec_famAt_def,Expr_consts_mkAppN,Expr_consts_def,MEM_FLAT,MEM_MAP,MEM_APPEND] >>
  metis_tac[Expr_consts_varsAt,MEM]
QED

(* Lean: Fragment.IndSpec.consts_classTy  BlockModel.lean:385 *)
Theorem IndSpec_consts_classTy:
  IndSpec_Scoped SS env ==> !NN. SS.nest = SOME NN ==>
  !oo c. MEM c (Expr_consts (IndSpec_classTy SS NN oo)) ==> c = SS.toIndBase.name \/ IS_SOME (Env_findQ env c)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  fs[IndSpec_NestScoped_def] >>
  qpat_x_assum `!N. SS.nest = SOME N ==> _` (qspec_then `NN` mp_tac) >>
  simp[] >> strip_tac >>
  rw[IndSpec_classTy_def,Expr_consts_mkAppN,Expr_consts_def,MEM_FLAT,MEM_MAP,
     IndSpec_classArgs_def,MEM_APPEND] >>
  fs[Expr_consts_liftN]
  >- metis_tac[MEM_TAKE,Expr_Scoped_def]
  >- (irule (MP_CANON IndSpec_consts_famAt) >>
      qexistsl_tac [`MAP (\x. Expr_liftN oo x 0) NN.idx`,`oo`] >>
      simp[] >> rw[MEM_MAP] >> fs[Expr_consts_liftN] >> metis_tac[Expr_Scoped_def]) >>
  metis_tac[MEM_DROP_IMP,Expr_Scoped_def]
QED

(* Lean: Fragment.IndSpec.consts_fieldDom  BlockModel.lean:410 *)
Theorem IndSpec_consts_fieldDom:
  IndSpec_Scoped SS env ==> !k f. IndSpec_fieldScoped SS env k f ==>
  !c. MEM c (Expr_consts (IndSpec_fieldDom SS k f)) ==> c = SS.toIndBase.name \/ IS_SOME (Env_findQ env c)
Proof
  strip_tac >> gen_tac >> Cases >>
  simp[IndSpec_fieldScoped_def,IndSpec_fieldDom_def] >>
  rpt strip_tac
  >- metis_tac[Expr_Scoped_def]
  >- (drule Expr_consts_mkPis >> strip_tac
      >- (irule (MP_CANON IndSpec_consts_famAt) >>
          metis_tac[Expr_Scoped_def]) >>
      metis_tac[Expr_Scoped_def,MEM_EL,oEL_EQ_EL]) >>
  Cases_on `SS.nest` >> gvs[] >> metis_tac[IndSpec_consts_classTy]
QED

Triviality block_mem_oEL:
  !xs i x. oEL i xs = SOME x ==> MEM x xs
Proof
  Induct >> simp[oEL_def] >> rpt gen_tac >> Cases_on `i` >>
  simp[oEL_def] >> metis_tac[]
QED

Triviality block_oEL_mem:
  !xs x. MEM x xs ==> ?i. oEL i xs = SOME x
Proof
  Induct >> simp[oEL_def] >> rpt strip_tac
  >- (qexists_tac `0` >> simp[oEL_def]) >>
  res_tac >> qexists_tac `SUC i` >> simp[oEL_def]
QED

(* Lean: Fragment.IndSpec.Agree.ctorSet_eq  BlockModel.lean:435 *)
Theorem IndSpec_Agree_ctorSet_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !j c. MEM c SS.toIndBase.ctors ==>
    IndSpec_ctorSet L SS M ls j c = IndSpec_ctorSet L SS M' ls' j c
Proof
  rpt strip_tac >>
  `IndSpec_ctorVal L SS ls = IndSpec_ctorVal L SS ls'` by metis_tac[IndSpec_Agree_ctorVal_eq] >>
  `IndSpec_Scoped SS env` by fs[IndSpec_Agree_def] >>
  simp[IndSpec_ctorSet_def] >> irule lamCtx_congr2 >>
  simp[CtxAgree_def] >> rpt strip_tac >>
  drule block_mem_oEL >> simp[MEM_APPEND] >> strip_tac >>
  irule (MP_CANON IndSpec_Agree_M1_read) >> simp[] >> qexists_tac `env` >> simp[]
  >- (drule IndSpec_mem_fieldCtx >> strip_tac >> gvs[] >>
      `IndSpec_fieldScoped SS env (LENGTH c.fields - (i' + 1)) f` by
        (fs[IndSpec_Scoped_def] >> metis_tac[]) >>
      metis_tac[IndSpec_consts_fieldDom]) >>
  metis_tac[IndSpec_Scoped_params_in,Expr_Scoped_def]
QED

(* Lean: Fragment.IndSpec.Agree.domsBounded_imp  BlockModel.lean:449 *)
Theorem IndSpec_Agree_domsBounded_imp:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !ps. IndSpec_DomsBounded L SS M ls ps ==> IndSpec_DomsBounded L SS M' ls' ps
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  `IndSpec_z SS ls = IndSpec_z SS ls'` by metis_tac[IndSpec_Agree_z_eq] >>
  `IndSpec_u0 SS ls = IndSpec_u0 SS ls'` by metis_tac[IndSpec_Agree_u0_eq] >>
  `IndSpec_Scoped SS env` by fs[IndSpec_Agree_def] >>
  simp[IndSpec_DomsBounded_def] >> rpt strip_tac >>
  `IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH c.fields - k) c.fields) fs` by (
    sg `!f'. MEM f' (DROP (LENGTH c.fields - k) c.fields) ==> ?k'. IndSpec_fieldScoped SS env k' f'`
    >- metis_tac[MEM_DROP_IMP,IndSpec_Scoped_fields_in] >>
    metis_tac[IndSpec_Agree_fitsFields_iff]) >>
  `IndSpec_fieldScoped SS env k f` by (
    `LENGTH c.fields - (LENGTH c.fields - (k + 1) + 1) = k` by decide_tac >>
    fs[IndSpec_Scoped_def] >>
    qpat_x_assum `!c. MEM c SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >>
    simp[] >> strip_tac >>
    qpat_x_assum `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env _ f`
      (qspecl_then [`LENGTH c.fields - (k + 1)`,`f`] mp_tac) >> simp[]) >>
  qpat_x_assum `~IndSpec_z SS ls' ==> _` mp_tac >>
  simp[] >> disch_then (qspec_then `WW` mp_tac) >> simp[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`k`,`f`] mp_tac) >> simp[] >>
  disch_then (qspec_then `fs` mp_tac) >> simp[] >>
  Cases_on `f` >> fs[IndSpec_fieldScoped_def]
  >- metis_tac[IndSpec_Agree_read] >>
  strip_tac >> rpt strip_tac >>
  `CtxAgree L M M' (IndSpec_psi SS ls) (IndSpec_psi SS ls')
       (consList fs (envP L ps)) (consList fs (envP L ps)) (DROP (t + 1) l)` by (
    irule IndSpec_Agree_ctxAgree >> simp[] >> qexists_tac `env` >> simp[] >>
    rpt strip_tac >> `MEM AA l` by metis_tac[MEM_DROP_IMP] >>
    qpat_x_assum `MEM AA l` (strip_assume_tac o MATCH_MP block_oEL_mem) >> metis_tac[]) >>
  `FitsVals L M (IndSpec_psi SS ls) (consList fs (envP L ps)) (DROP (t + 1) l) ys` by
    metis_tac[FitsVals_congr2] >>
  metis_tac[IndSpec_Agree_read]
QED

(* Lean: Fragment.IndSpec.BlockLaw_transport  BlockModel.lean:503 *)
Theorem IndSpec_BlockLaw_transport:
  IndLib L ==> AgreeOn env M M' ==> IndSpec_BlockLaw L SS env M ==>
  IndSpec_BlockLaw L SS env M'
Proof
  rw[IndSpec_BlockLaw_def] >>
  `!l. IndSpec_Agree SS env M M' l l` by simp[IndSpec_Agree_def,IndSpec_contScoped_of_plain] >>
  fs[AgreeOn_def] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[IndSpec_Agree_famSet_eq,IS_SOME_DEF]
  >- (drule block_mem_oEL >> strip_tac >>
      `IS_SOME (Env_findQ env c.name)` by metis_tac[IS_SOME_DEF] >>
      `M' c.name ls = M c.name ls` by metis_tac[] >>
      pop_assum SUBST1_TAC >> metis_tac[IndSpec_Agree_ctorSet_eq]) >>
  irule IndSpec_Agree_domsBounded_imp >> simp[] >>
  qexistsl_tac [`M`,`env`,`ls`] >> simp[] >> metis_tac[IndSpec_Agree_fitsParams_iff]
QED

(* Lean: Fragment.IndSpec.BlockLaw_add  BlockModel.lean:516 *)
Theorem IndSpec_BlockLaw_add:
  IndLib L ==> IndSpec_BlockLaw L SS env M ==>
  !c ci. Env_findQ env c = NONE ==> IndSpec_BlockLaw L SS (Env_add env c ci) M
Proof
  rw[IndSpec_BlockLaw_def] >> rpt conj_tac
  >- metis_tac[IndSpec_Scoped_mono,Env_isSome_findQ_add]
  >> rpt strip_tac >> metis_tac[Env_findQ_add_of_ne,Env_ne_of_isSome_findQ,IS_SOME_DEF]
QED

(* Lean: Fragment.IndSpec.BlockLaw_foldl  BlockModel.lean:528 *)
Theorem IndSpec_BlockLaw_foldl:
  IndLib L ==> IndSpec_BlockLaw L SS env M ==>
  (!c. MEM c cs ==> Env_findQ env c.name = NONE) ==>
  ALL_DISTINCT (MAP (\(c : CtorSpec). c.name) cs) ==>
  IndSpec_BlockLaw L SS (FOLDL (\e c. Env_add e c.name (v c)) env cs) M
Proof
  qid_spec_tac `env` >> Induct_on `cs` >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >> conj_tac
  >- (rpt strip_tac >> `c.name <> h.name` by metis_tac[MEM_MAP] >>
      metis_tac[Env_findQ_add_of_ne]) >>
  irule (MP_CANON IndSpec_BlockLaw_add) >> simp[]
QED

(* Lean: Fragment.install_def'  BlockModel.lean:549 *)
Theorem install_def':
  IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
  !M. BlockModel L env M ==> DefOk lo env c ci ==>
    ?M'. BlockModel L (Env_add env c ci) M' /\
      (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
      (!v. ci.kind = ConstKind_defn v ==> !ls. M' c ls = defVal L M ci v ls)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt strip_tac >>
  fs[BlockModel_def] >>
  qspecl_then [`L`,`lo`,`env`,`c`,`ci`] mp_tac install_def >>
  simp[] >> disch_then (qspec_then `M` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `M'` >> simp[] >>
  `AgreeOn env M M'` by metis_tac[AgreeOn_def] >>
  `Env_findQ env c = NONE /\ (?v. ci.kind = ConstKind_defn v)` by metis_tac[DefOk_def] >>
  rpt strip_tac >> fs[Env_findQ_add] >> gvs[AllCaseEqs()] >>
  metis_tac[IndSpec_BlockLaw_transport,IndSpec_BlockLaw_add]
QED
