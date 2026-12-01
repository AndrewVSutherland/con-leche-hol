Theory Frag_IndSem_8
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7

Theorem famOp_admissible[local]:
  IndLib L ==> ~IndSpec_z SS ls ==>
  L.Mem x (IndSpec_famOp L SS M ls ps WW iss) ==>
  x <> L.pt /\ ~L.Mem x L.pt
Proof
  strip_tac >> strip_tac >>
  simp[IndSpec_mem_famOp, IndSpec_Inst_def] >>
  rpt strip_tac >> gvs[IndSpec_ctorVal_def, IndLib_def]
QED

(* Lean: Fragment.IndSpec.adm_Fam_of  IndSem.lean:1596 *)

Theorem IndSpec_adm_Fam_of:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_ContOk L SS M ls ps ==> !iss. IndSpec_adm L SS ls (IndSpec_Fam L SS M ls ps iss) = IndSpec_Fam L SS M ls ps iss
Proof
  rpt strip_tac >> Cases_on `IndSpec_z SS ls` >- simp[IndSpec_adm_def] >>
  irule IndSpec_adm_eq_self >> simp[IndSpec_Fam_def] >>
  `UnivLib L` by fs[IndLib_def] >>
  `MonoFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps)` by
    metis_tac[IndSpec_famOp_mono] >>
  Cases_on `?X. IsClosedFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) X`
  >- (
    qpat_assum `MonoFam _ _ _` (fn th =>
      mp_tac (ISPECL (snd (strip_comb (concl th))) lfpFamSet_induction)) >>
    simp[] >>
    disch_then (qspec_then `\i x. x <> L.pt /\ ~L.Mem x L.pt` mp_tac) >>
    impl_tac >- metis_tac[famOp_admissible] >>
    metis_tac[]
  ) >>
  `lfpFamSet L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) =
    (\i. UnivLib_empty L)` by metis_tac[lfpFamSet_of_not] >>
  simp[UnivLib_not_mem_empty]
QED

(* Lean: Fragment.IndSpec.famSetF  IndSem.lean:1630 *)
Definition IndSpec_famSetF_def:
  IndSpec_famSetF L SS M ls FF =
    lamCtx L M (IndSpec_psi SS ls) (base L) (SS.toIndBase.indices ++ SS.toIndBase.params) (\rho'.
      FF ls (readEnv (IndSpec_nP SS) (shiftE (IndSpec_nI SS) 0 rho')) (readEnv (IndSpec_nI SS) rho'))
End

(* Lean: Fragment.IndSpec.famSet  IndSem.lean:1641 *)
Definition IndSpec_famSet_def:
  IndSpec_famSet L SS M ls = IndSpec_famSetF L SS M ls (IndSpec_Fam L SS M)
End

(* Lean: Fragment.IndSpec.famSet_eq_famSetF  IndSem.lean:1645 *)
Theorem IndSpec_famSet_eq_famSetF:
  IndLib L ==> IndSpec_famSet L SS M ls = IndSpec_famSetF L SS M ls (IndSpec_Fam L SS M)
Proof
  simp[IndSpec_famSet_def]
QED

(* Lean: Fragment.IndSpec.M₁F  IndSem.lean:1647 *)
Definition IndSpec_M1F_def:
  IndSpec_M1F L SS M FF n ls' = if n = SS.toIndBase.name then IndSpec_famSetF L SS M ls' FF else M n ls'
End

(* Lean: Fragment.IndSpec.M₁  IndSem.lean:1651 *)
Definition IndSpec_M1_def:
  IndSpec_M1 L SS M = IndSpec_M1F L SS M (IndSpec_Fam L SS M)
End

(* Lean: Fragment.IndSpec.ctorSet  IndSem.lean:1656 *)
Definition IndSpec_ctorSet_def:
  IndSpec_ctorSet L SS M ls j (c : CtorSpec) =
    lamCtx L (IndSpec_M1 L SS M) (IndSpec_psi SS ls) (base L) (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)
      (\rho'. IndSpec_ctorVal L SS ls j (readEnv (LENGTH c.fields) rho'))
End

(* Lean: Fragment.IndSpec.M₂  IndSem.lean:1663 *)
Definition IndSpec_M2_def:
  IndSpec_M2 L SS M n ls' =
    case IndSpec_ctorOfQ SS n of SOME (j,c) => IndSpec_ctorSet L SS M ls' j c | NONE => IndSpec_M1 L SS M n ls'
End
