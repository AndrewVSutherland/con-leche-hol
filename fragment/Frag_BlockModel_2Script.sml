Theory Frag_BlockModel_2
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
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_BlockModel_1

(* Lean: Fragment.IndSpec.Agree.fitsParams_iff  BlockModel.lean:209 *)
Theorem IndSpec_Agree_fitsParams_iff:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps <=>
       FitsVals L M' (IndSpec_psi SS ls') (base L) SS.toIndBase.params ps
Proof
  rpt strip_tac >> irule FitsVals_congr2 >> simp[] >>
  irule IndSpec_Agree_ctxAgree >>
  metis_tac[IndSpec_Agree_def, IndSpec_Scoped_params_in]
QED

(* Lean: Fragment.IndSpec.Agree.z_eq  BlockModel.lean:216 *)
Theorem IndSpec_Agree_z_eq:
  IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_z SS ls = IndSpec_z SS ls'
Proof
  simp[IndSpec_Agree_def, IndSpec_z_def, IndSpec_u0_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Agree.u₀_eq  BlockModel.lean:221 *)
Theorem IndSpec_Agree_u0_eq:
  IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_u0 SS ls = IndSpec_u0 SS ls'
Proof
  simp[IndSpec_Agree_def, IndSpec_u0_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Agree.lsK_eq  BlockModel.lean:226 *)
Theorem IndSpec_Agree_lsK_eq:
  IndSpec_Agree SS env M M' ls ls' ==>
  !NN. IndSpec_lsK SS ls NN = IndSpec_lsK SS ls' NN
Proof
  simp[IndSpec_Agree_def, IndSpec_lsK_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Agree.ctorVal_eq  BlockModel.lean:230 *)
Theorem IndSpec_Agree_ctorVal_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_ctorVal L SS ls = IndSpec_ctorVal L SS ls'
Proof
  rpt strip_tac >>
  imp_res_tac IndSpec_Agree_z_eq >>
  simp[FUN_EQ_THM, IndSpec_ctorVal_def]
QED

(* Lean: Fragment.IndSpec.Agree.idxVals_eq  BlockModel.lean:236 *)
Theorem IndSpec_Agree_idxVals_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !k es. (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams k e) ==>
    !rho. IndSpec_idxVals L SS M ls rho es = IndSpec_idxVals L SS M' ls' rho es
Proof
  rpt strip_tac >> simp[IndSpec_idxVals_def] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  metis_tac[IndSpec_Agree_read]
QED

(* Lean: Fragment.IndSpec.Agree.classArgsV_eq  BlockModel.lean:243 *)
Theorem IndSpec_Agree_classArgsV_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !NN. SS.nest = SOME NN ==>
    !ps XX. IndSpec_classArgsV L SS M ls NN ps XX = IndSpec_classArgsV L SS M' ls' NN ps XX
Proof
  rpt strip_tac >>
  ‘IndSpec_NestScoped SS env’ by
    fs[IndSpec_Agree_def, IndSpec_Scoped_def] >>
  ‘!e. MEM e NN.args ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e’ by
    fs[IndSpec_NestScoped_def] >>
  ‘!e. MEM e NN.args ==>
       interp L M (IndSpec_psi SS ls) (envP L ps) e =
       interp L M' (IndSpec_psi SS ls') (envP L ps) e’ by
    metis_tac[IndSpec_Agree_read] >>
  ‘!e. MEM e (TAKE NN.p NN.args) \/ MEM e (DROP NN.p NN.args) ==> MEM e NN.args’ by
    metis_tac[MEM_APPEND, TAKE_DROP] >>
  simp[IndSpec_classArgsV_def] >>
  ‘MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (TAKE NN.p NN.args) =
   MAP (interp L M' (IndSpec_psi SS ls') (envP L ps)) (TAKE NN.p NN.args)’ by
    (irule MAP_CONG >> simp[] >> metis_tac[]) >>
  ‘MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP NN.p NN.args) =
   MAP (interp L M' (IndSpec_psi SS ls') (envP L ps)) (DROP NN.p NN.args)’ by
    (irule MAP_CONG >> simp[] >> metis_tac[]) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.Agree.classSet_eq  BlockModel.lean:254 *)
Theorem IndSpec_Agree_classSet_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !NN. SS.nest = SOME NN ==>
    IndSpec_classSet L SS M ls NN = IndSpec_classSet L SS M' ls' NN
Proof
  rpt strip_tac >>
  ‘IndSpec_NestScoped SS env’ by
    fs[IndSpec_Agree_def, IndSpec_Scoped_def] >>
  ‘IS_SOME (Env_findQ env NN.K.name)’ by fs[IndSpec_NestScoped_def] >>
  ‘M NN.K.name = M' NN.K.name’ by
    fs[IndSpec_Agree_def, AgreeOn_def, FUN_EQ_THM] >>
  ‘IndSpec_adm L SS ls = IndSpec_adm L SS ls'’ by
    metis_tac[IndSpec_adm_congr_ls, IndSpec_Agree_def] >>
  drule IndSpec_Agree_lsK_eq >> disch_tac >>
  drule_all IndSpec_Agree_classArgsV_eq >> disch_tac >>
  simp[FUN_EQ_THM, IndSpec_classSet_def]
QED

(* Lean: Fragment.IndSpec.Agree.memberIdx_eq  BlockModel.lean:261 *)
Theorem IndSpec_Agree_memberIdx_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !NN. SS.nest = SOME NN ==>
    IndSpec_memberIdx L SS M ls NN = IndSpec_memberIdx L SS M' ls' NN
Proof
  rpt strip_tac >>
  ‘IndSpec_NestScoped SS env’ by
    fs[IndSpec_Agree_def, IndSpec_Scoped_def] >>
  ‘!e. MEM e NN.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e’ by
    fs[IndSpec_NestScoped_def] >>
  simp[FUN_EQ_THM, IndSpec_memberIdx_def] >>
  metis_tac[IndSpec_Agree_idxVals_eq]
QED

(* Lean: Fragment.IndSpec.Agree.fieldSet_eq  BlockModel.lean:275 *)
Theorem IndSpec_Agree_fieldSet_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !WW ps fs k f. IndSpec_fieldScoped SS env k f ==>
    IndSpec_fieldSet L SS M ls WW ps fs f = IndSpec_fieldSet L SS M' ls' WW ps fs f
Proof
  rpt strip_tac >> Cases_on `f` >> fs[IndSpec_fieldScoped_def]
  >- (simp[IndSpec_fieldSet_def] >> metis_tac[IndSpec_Agree_read])
  >- (rename1 `IndSpec_fieldSet L SS M ls WW ps fs (Field_reflexive tele es)` >>
      ‘IndSpec_adm L SS ls = IndSpec_adm L SS ls'’ by
        metis_tac[IndSpec_adm_congr_ls, IndSpec_Agree_def] >>
      ‘!rho. IndSpec_idxVals L SS M ls rho es = IndSpec_idxVals L SS M' ls' rho es’ by
        metis_tac[IndSpec_Agree_idxVals_eq] >>
      ‘!AA. MEM AA tele ==> ?n. Expr_Scoped env SS.toIndBase.lparams n AA’ by
        metis_tac[MEM_EL, oEL_EQ_EL] >>
      simp[IndSpec_fieldSet_def, IndSpec_reflBody_def] >>
      irule piCtx_congr2 >> simp[] >>
      irule IndSpec_Agree_ctxAgree >> metis_tac[])
  >- (Cases_on `SS.nest` >> fs[IndSpec_fieldSet_def] >>
      drule_all IndSpec_Agree_classSet_eq >> disch_tac >>
      drule_all IndSpec_Agree_memberIdx_eq >> disch_tac >> simp[])
QED

(* Lean: Fragment.IndSpec.Agree.fitsFields_iff  BlockModel.lean:296 *)
Theorem IndSpec_Agree_fitsFields_iff:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !WW ps fields. (!f. MEM f fields ==> ?k. IndSpec_fieldScoped SS env k f) ==>
    !vs. IndSpec_FitsFields L SS M ls WW ps fields vs <=>
         IndSpec_FitsFields L SS M' ls' WW ps fields vs
Proof
  disch_tac >> disch_tac >> gen_tac >> gen_tac >> Induct_on `fields` >>
  simp[IndSpec_FitsFields_def] >- (Cases >> simp[IndSpec_FitsFields_def]) >>
  gen_tac >> strip_tac >> Cases >> simp[IndSpec_FitsFields_def] >>
  metis_tac[IndSpec_Agree_fieldSet_eq]
QED

(* Lean: Fragment.IndSpec.Agree.fitsSet_eq  BlockModel.lean:308 *)
Theorem IndSpec_Agree_fitsSet_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !WW ps fields. (!f. MEM f fields ==> ?k. IndSpec_fieldScoped SS env k f) ==>
    IndSpec_fitsSet L SS M ls WW ps fields = IndSpec_fitsSet L SS M' ls' WW ps fields
Proof
  disch_tac >> disch_tac >> gen_tac >> gen_tac >> Induct_on `fields` >>
  simp[IndSpec_fitsSet_def] >> rpt strip_tac >>
  ‘IndSpec_fitsSet L SS M ls WW ps fields = IndSpec_fitsSet L SS M' ls' WW ps fields’ by
    metis_tac[] >>
  ‘!vs. IndSpec_fieldSet L SS M ls WW ps vs h = IndSpec_fieldSet L SS M' ls' WW ps vs h’ by
    metis_tac[IndSpec_Agree_fieldSet_eq] >>
  simp[]
QED

(* Lean: Fragment.IndSpec.Agree.famOp_eq  BlockModel.lean:319 *)
Theorem IndSpec_Agree_famOp_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !ps. IndSpec_famOp L SS M ls ps = IndSpec_famOp L SS M' ls' ps
Proof
  rpt strip_tac >> simp[FUN_EQ_THM, IndSpec_famOp_def] >>
  rpt gen_tac >> AP_TERM_TAC >> irule MAP_CONG >> simp[MEM_COUNT_LIST] >>
  rpt strip_tac >> rename1 `j < IndSpec_n SS` >>
  drule IndSpec_getD_mem >> disch_tac >>
  ‘IndSpec_Scoped SS env’ by fs[IndSpec_Agree_def] >>
  qabbrev_tac ‘c = List_getD SS.toIndBase.ctors j (<| name := ""; fields := []; idx := [] |> : CtorSpec)’ >>
  ‘!f. MEM f c.fields ==> ?k. IndSpec_fieldScoped SS env k f’ by
    metis_tac[IndSpec_Scoped_fields_in] >>
  ‘!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e’ by
    metis_tac[IndSpec_Scoped_idx_in] >>
  ‘!rho. IndSpec_idxVals L SS M ls rho c.idx = IndSpec_idxVals L SS M' ls' rho c.idx’ by
    metis_tac[IndSpec_Agree_idxVals_eq] >>
  drule_all IndSpec_Agree_ctorVal_eq >> disch_tac >>
  drule_all IndSpec_Agree_fitsSet_eq >> disch_tac >>
  simp[IndSpec_ctorFibre_def]
QED

(* Lean: Fragment.IndSpec.Agree.Fam_eq  BlockModel.lean:334 *)
Theorem IndSpec_Agree_Fam_eq:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_Fam L SS M ls = IndSpec_Fam L SS M' ls'
Proof
  rpt strip_tac >>
  drule IndSpec_Agree_u0_eq >> disch_tac >>
  drule_all IndSpec_Agree_famOp_eq >> disch_tac >>
  simp[FUN_EQ_THM, IndSpec_Fam_def]
QED
