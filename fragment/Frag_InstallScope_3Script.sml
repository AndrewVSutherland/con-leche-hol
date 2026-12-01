Theory Frag_InstallScope_3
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1
  Frag_InstallScope_2 indexedLists
Libs
  intLib

(* Lean: Fragment.IndSpec.lparamsIn_fieldDom  InstallScope.lean:371 *)
Theorem IndSpec_lparamsIn_fieldDom:
  !SS env. IndSpec_Scoped SS env ==> !k f. IndSpec_fieldScoped SS env k f ==> !k'. Expr_lparamsIn SS.toIndBase.lparams (IndSpec_fieldDom SS k' f)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Cases >>
  simp[IndSpec_fieldScoped_def, IndSpec_fieldDom_def] >> rpt strip_tac
  >- fs[Expr_Scoped_def]
  >- (irule Expr_lparamsIn_mkPis >> conj_tac
      >- (simp[MEM_EL] >> rpt strip_tac >>
          metis_tac[oEL_EQ_EL, Expr_Scoped_def])
      >> irule IndSpec_lparamsIn_famAt >> metis_tac[Expr_Scoped_def])
  >> Cases_on `SS.nest` >> gvs[] >> metis_tac[IndSpec_lparamsIn_classTy]
QED

(* Lean: Fragment.IndSpec.mem_fieldCtx  InstallScope.lean:387 *)
Theorem IndSpec_mem_fieldCtx:
  !SS fs A. MEM A (IndSpec_fieldCtx SS fs) ==>
    ?i f. oEL i fs = SOME f /\ A = IndSpec_fieldDom SS (LENGTH fs - 1 - i) f
Proof
  rpt gen_tac >> simp[MEM_EL] >> strip_tac >>
  sg `oEL n (IndSpec_fieldCtx SS fs) = SOME A`
  >- simp[oEL_EQ_EL] >>
  pop_assum mp_tac >> simp[IndSpec_fieldCtx_getElemQ] >>
  Cases_on `oEL n fs` >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.fieldScoped_of_getElem?  InstallScope.lean:396 *)
Theorem IndSpec_fieldScoped_of_getElemQ:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !i f. oEL i c.fields = SOME f ==>
    IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f
Proof
  rw[IndSpec_Scoped_def] >> res_tac
QED

(* Lean: Fragment.IndSpec.fieldScoped_of_mem_recFields  InstallScope.lean:401 *)
Theorem IndSpec_fieldScoped_of_mem_recFields:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !kf. MEM kf (CtorSpec_recFields c) ==>
    IndSpec_fieldScoped SS env (FST kf) (SND kf) /\ FST kf < LENGTH c.fields
Proof
  rpt strip_tac >> drule mem_recFields >> strip_tac >> simp[] >>
  sg `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - FST kf) = FST kf`
  >- intLib.ARITH_TAC >> metis_tac[IndSpec_fieldScoped_of_getElemQ]
QED

(* Lean: Fragment.IndSpec.lparamsIn_fieldCtx  InstallScope.lean:410 *)
Theorem IndSpec_lparamsIn_fieldCtx:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !A. MEM A (IndSpec_fieldCtx SS c.fields) ==> Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rpt strip_tac >> drule IndSpec_mem_fieldCtx >>
  metis_tac[IndSpec_lparamsIn_fieldDom, IndSpec_fieldScoped_of_getElemQ]
QED

(* Lean: Fragment.IndSpec.lparamsIn_idx  InstallScope.lean:417 *)
Theorem IndSpec_lparamsIn_idx:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !e. MEM e c.idx ==> Expr_lparamsIn SS.toIndBase.lparams e
Proof
  rw[IndSpec_Scoped_def] >> res_tac >> fs[Expr_Scoped_def]
QED

(* Lean: Fragment.IndSpec.lparamsIn_indType  InstallScope.lean:423 *)
Theorem IndSpec_lparamsIn_indType:
  !SS env. IndSpec_Scoped SS env ==> Expr_lparamsIn SS.toIndBase.lparams (IndSpec_indType SS)
Proof
  rw[IndSpec_indType_def] >> irule Expr_lparamsIn_mkPis >> conj_tac
  >- (simp[MEM_APPEND] >> metis_tac[IndSpec_lparamsIn_indices, IndSpec_lparamsIn_params])
  >> fs[Expr_lparamsIn_def, IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ctorType  InstallScope.lean:433 *)
Theorem IndSpec_lparamsIn_ctorType:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> Expr_lparamsIn SS.toIndBase.lparams (IndSpec_ctorType SS c)
Proof
  rw[IndSpec_ctorType_def] >> irule Expr_lparamsIn_mkPis >> conj_tac
  >- (simp[MEM_APPEND] >> metis_tac[IndSpec_lparamsIn_fieldCtx, IndSpec_lparamsIn_params])
  >> irule IndSpec_lparamsIn_famAt >> metis_tac[IndSpec_lparamsIn_idx]
QED

Theorem recLparams_mono_local:
  Expr_lparamsIn SS.toIndBase.lparams e ==> Expr_lparamsIn (IndSpec_recLparams SS) e
Proof
  metis_tac[Expr_lparamsIn_mono, IndSpec_lparams_sub_recLparams]
QED

(* Lean: Fragment.IndSpec.lparamsIn_motiveTy  InstallScope.lean:443 *)
Theorem IndSpec_lparamsIn_motiveTy:
  !SS env. IndSpec_Scoped SS env ==> Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_motiveTy SS)
Proof
  rw[IndSpec_motiveTy_def] >> irule Expr_lparamsIn_mkPis >> conj_tac
  >- (simp[] >> metis_tac[recLparams_mono_local, IndSpec_lparamsIn_famVars,
                           IndSpec_lparamsIn_indices])
  >> simp[Expr_lparamsIn_def, IndSpec_ell_paramsIn]
QED

(* Lean: Fragment.IndSpec.lparamsIn_ihTy  InstallScope.lean:454 *)
Theorem IndSpec_lparamsIn_ihTy:
  !SS env k f. IndSpec_fieldScoped SS env k f ==> !nF k' l oo. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_ihTy nF k' l oo f)
Proof
  rpt gen_tac >> Cases_on `f` >>
  simp[IndSpec_ihTy_def, Expr_lparamsIn_def, Level_paramsIn_def,
       IndSpec_fieldScoped_def, Expr_Scoped_def] >> rpt strip_tac
  >- (irule Expr_lparamsIn_mkPis >> conj_tac
      >- (rpt strip_tac >> drule Expr_mem_liftCtx >> strip_tac >>
          gvs[Expr_lparamsIn_atCtx] >> irule recLparams_mono_local >> metis_tac[])
      >> irule Expr_lparamsIn_mkAppN >>
      simp[Expr_lparamsIn_def, MEM_APPEND, MEM_MAP] >> rpt strip_tac
      >- (gvs[Expr_lparamsIn_atCtx] >> irule recLparams_mono_local >> metis_tac[])
      >> gvs[] >> irule Expr_lparamsIn_mkAppN >> simp[Expr_lparamsIn_def] >>
      metis_tac[Expr_lparamsIn_varsAt])
  >> simp[Expr_mkAppN_def, Expr_lparamsIn_def]
QED

(* Lean: Fragment.IndSpec.mem_ihCtx  InstallScope.lean:477 *)
Theorem IndSpec_mem_ihCtx:
  !c j A. MEM A (IndSpec_ihCtx c j) ==>
    ?kf. MEM kf (CtorSpec_recFields c) /\
      ?l. A = IndSpec_ihTy (LENGTH c.fields) (FST kf) l (j + 1) (SND kf)
Proof
  simp[IndSpec_ihCtx_def, MEM_REVERSE, MEM_MAPi] >> metis_tac[EL_MEM]
QED

(* Lean: Fragment.IndSpec.lparamsIn_fieldCtxAt  InstallScope.lean:485 *)
Theorem IndSpec_lparamsIn_fieldCtxAt:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !oo A. MEM A (IndSpec_fieldCtxAt SS c oo) ==> Expr_lparamsIn SS.toIndBase.lparams A
Proof
  rw[IndSpec_fieldCtxAt_def] >> drule Expr_mem_liftCtx >> strip_tac >>
  gvs[Expr_lparamsIn_liftN] >>
  metis_tac[oEL_EQ_EL, EL_MEM, IndSpec_lparamsIn_fieldCtx]
QED

(* Lean: Fragment.IndSpec.lparamsIn_minorTy  InstallScope.lean:494 *)
Theorem IndSpec_lparamsIn_minorTy:
  !SS env. IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==> !j. Expr_lparamsIn (IndSpec_recLparams SS) (IndSpec_minorTy SS c j)
Proof
  rw[IndSpec_minorTy_def] >> irule Expr_lparamsIn_mkPis >> conj_tac
  >- (simp[MEM_APPEND] >> rpt strip_tac
      >- (drule IndSpec_mem_ihCtx >> strip_tac >> gvs[] >>
          metis_tac[IndSpec_lparamsIn_ihTy, IndSpec_fieldScoped_of_mem_recFields])
      >> metis_tac[IndSpec_lparamsIn_fieldCtxAt, recLparams_mono_local])
  >> irule Expr_lparamsIn_mkAppN >>
  simp[Expr_lparamsIn_def, MEM_APPEND, MEM_MAP] >> rpt strip_tac
  >- (gvs[Expr_lparamsIn_atCtx] >>
      metis_tac[recLparams_mono_local, IndSpec_lparamsIn_idx])
  >> gvs[] >> irule Expr_lparamsIn_mkAppN >> simp[MEM_APPEND] >>
  metis_tac[recLparams_mono_local, IndSpec_lparamsIn_const_lvls, Expr_lparamsIn_varsAt]
QED

(* Lean: Fragment.IndSpec.mem_minorsCtx  InstallScope.lean:517 *)
Theorem IndSpec_mem_minorsCtx:
  !SS A. MEM A (IndSpec_minorsCtx SS) ==>
    ?j c. oEL j SS.toIndBase.ctors = SOME c /\ A = IndSpec_minorTy SS c j
Proof
  rw[IndSpec_minorsCtx_def, IndSpec_n_def, MEM_REVERSE, MEM_MAP, MEM_COUNT_LIST] >>
  qexists_tac `j` >> simp[List_getD_def, oEL_THM, Option_getD_def]
QED
