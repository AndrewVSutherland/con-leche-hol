Theory Frag_InstallInd_3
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
  Frag_InstallInd_1 Frag_InstallInd_2

(* Lean: Fragment.IndSpec.CtxWD_getElem?  InstallInd.lean:393 *)
Theorem IndSpec_CtxWD_getElemQ:
  IndLib (L : 'V lib) ==> CtxWD L M' phi rho Gamma ==> oEL i Gamma = SOME AA ==> !vs.
  FitsVals L M' phi rho (DROP (i + 1) Gamma) vs ==> WellDenoted L M' phi (consList vs rho) AA
Proof
  disch_tac
  >> `SetLib L` by fs[IndLib_def, UnivLib_def]
  >> qid_spec_tac `i`
  >> Induct_on `Gamma`
  >> simp[oEL_def]
  >> Cases_on `i`
  >> fs[CtxWD_cons, oEL_def, ADD_CLAUSES, GSYM ADD1]
  >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.CtxAgree_drop  InstallInd.lean:406 *)
Theorem IndSpec_CtxAgree_drop:
  IndLib (L : 'V lib) ==> CtxAgree L M1 M2 phi1 phi2 rho1 rho2 Gamma ==> !n. CtxAgree L M1 M2 phi1 phi2 rho1 rho2 (DROP n Gamma)
Proof
  simp[CtxAgree_def, oEL_DROP]
  >> rpt strip_tac
  >> qpat_x_assum `!j B. oEL j Gamma = SOME B ==> _`
       (qspecl_then [`n + i`, `AA`] mp_tac)
  >> `DROP (i + 1) (DROP n Gamma) = DROP (n + i + 1) Gamma` by
       simp[DROP_DROP_T, AC ADD_ASSOC ADD_COMM]
  >> fs[]
QED

(* Lean: Fragment.IndSpec.univ_of_sort_of  InstallInd.lean:417 *)
Theorem IndSpec_univ_of_sort_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> EnvModel L (IndSpec_envInd SS env) MX ==> Infer lo (IndSpec_envInd SS env) Gamma AA s ==> Red lo (IndSpec_envInd SS env) Gamma s (Expr_sort v) ==> !phi rho.
  Sat L (MX) phi Gamma rho ==> L.Mem (interp L (MX) phi rho AA) (L.univv (Level_eval phi v))
Proof
  rpt strip_tac
  >> `SetLib L` by fs[IndLib_def, UnivLib_def]
  >> `InferSem L (IndSpec_envInd SS env) MX phi Gamma AA s` by metis_tac[infer_sound]
  >> `RedSem L (IndSpec_envInd SS env) MX phi Gamma s (Expr_sort v)` by metis_tac[red_sound]
  >> fs[InferSem_def, RedSem_def]
  >> `interp L MX phi rho s <> L.pt` by metis_tac[SetLib_IsTy_ne_pt]
  >> `interp L MX phi rho s = SetLib_typeU L (Level_eval phi v)` by
       metis_tac[interp_sort]
  >> metis_tac[SetLib_mem_univ_of_mem_typeU]
QED
