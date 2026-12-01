Theory Frag_IndCommon_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_IndCommon_1

(* Lean: Fragment.IndSpec.adm_eq_self  IndCommon.lean:212 *)
Theorem IndSpec_adm_eq_self:
  IndLib L ==> !SS ls X.
    (!x. L.Mem x X ==> x <> L.pt /\ ~L.Mem x L.pt) ==> IndSpec_adm L SS ls X = X
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!a b. (!x. L.Mem x a <=> L.Mem x b) ==> a = b` by fs[SetLib_def] >>
  first_x_assum irule >> simp[IndSpec_mem_adm] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.adm_mem_univ  IndCommon.lean:219 *)
Theorem IndSpec_adm_mem_univ:
  IndLib L ==> !SS ls X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    L.Mem (IndSpec_adm L SS ls X) (L.univv (IndSpec_u0 SS ls))
Proof
  rpt strip_tac >> rw[IndSpec_adm_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!n A P. L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)` by fs[SetLib_def] >>
  first_x_assum irule >> first_assum ACCEPT_TAC
QED

Theorem adm_strict_aux[local]:
  IndLib L ==> !SS ls X. ~IndSpec_z SS ls ==> SetLib_Strict L (IndSpec_adm L SS ls X)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  drule SetLib_exists_mem_pt >> strip_tac >>
  `!x. L.Mem x (IndSpec_adm L SS ls X) <=>
       L.Mem x X /\ x <> L.pt /\ ~L.Mem x L.pt` by simp[IndSpec_mem_adm] >>
  simp[SetLib_Strict_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.adm_mem_typeU  IndCommon.lean:225 *)
Theorem IndSpec_adm_mem_typeU:
  IndLib L ==> !SS ls X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    L.Mem (IndSpec_adm L SS ls X) (SetLib_typeU L (IndSpec_u0 SS ls))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  Cases_on `IndSpec_u0 SS ls = 0`
  >- (`IndSpec_z SS ls` by simp[IndSpec_z_iff] >>
      fs[IndSpec_adm_true, SetLib_mem_typeU_zero]) >>
  `~IndSpec_z SS ls` by simp[IndSpec_z_iff] >>
  simp[SetLib_mem_typeU_pos, SetLib_IsTy_def] >>
  metis_tac[IndSpec_adm_mem_univ, adm_strict_aux]
QED

(* Lean: Fragment.IndSpec.IsTy_adm  IndCommon.lean:244 *)
Theorem IndSpec_IsTy_adm:
  IndLib L ==> !SS ls X. (IndSpec_z SS ls ==> L.Mem X (L.univv 0)) ==>
    SetLib_IsTy L (IndSpec_adm L SS ls X)
Proof
  rpt strip_tac >> Cases_on `IndSpec_z SS ls` >>
  fs[SetLib_IsTy_def, IndSpec_adm_true] >> metis_tac[adm_strict_aux]
QED

(* Lean: Fragment.IndSpec.strict_adm  IndCommon.lean:257 *)
Theorem IndSpec_strict_adm:
  IndLib L ==> !SS ls. ~IndSpec_z SS ls ==> !X. SetLib_Strict L (IndSpec_adm L SS ls X)
Proof
  metis_tac[adm_strict_aux]
QED

(* Lean: Fragment.IndSpec.mem_adm_of  IndCommon.lean:267 *)
Theorem IndSpec_mem_adm_of:
  IndLib L ==> !SS ls X X' x.
    L.Mem x (IndSpec_adm L SS ls X) ==> L.Mem x X' ==> L.Mem x (IndSpec_adm L SS ls X')
Proof
  rpt gen_tac >> strip_tac >> simp[IndSpec_mem_adm] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.reflBody  IndCommon.lean:272 *)
Definition IndSpec_reflBody_def:
  IndSpec_reflBody L SS ls (tele : Expr list) X =
    if tele = [] then X else IndSpec_adm L SS ls X
End

(* Lean: Fragment.IndSpec.reflBody_sub  IndCommon.lean:284 *)
Theorem IndSpec_reflBody_sub:
  IndLib L ==> !SS ls tele X. SetLib_Sub L (IndSpec_reflBody L SS ls tele X) X
Proof
  rpt strip_tac >> rw[IndSpec_reflBody_def] >>
  simp[SetLib_Sub_def, IndSpec_adm_sub]
QED

(* Lean: Fragment.IndSpec.mem_reflBody_of  IndCommon.lean:289 *)
Theorem IndSpec_mem_reflBody_of:
  IndLib L ==> !SS ls tele X X' x.
    L.Mem x (IndSpec_reflBody L SS ls tele X) ==> L.Mem x X' ==>
    L.Mem x (IndSpec_reflBody L SS ls tele X')
Proof
  rpt strip_tac >> Cases_on `tele = []` >> fs[IndSpec_reflBody_def] >>
  metis_tac[IndSpec_mem_adm_of]
QED

(* Lean: Fragment.IndSpec.IsTy_reflBody  IndCommon.lean:295 *)
Theorem IndSpec_IsTy_reflBody:
  IndLib L ==> !SS ls tele. tele <> [] ==> !X.
    (IndSpec_z SS ls ==> L.Mem X (L.univv 0)) ==> SetLib_IsTy L (IndSpec_reflBody L SS ls tele X)
Proof
  rpt strip_tac >> simp[IndSpec_reflBody_def, IndSpec_IsTy_adm]
QED

(* Lean: Fragment.IndSpec.reflBody_eq_self  IndCommon.lean:299 *)
Theorem IndSpec_reflBody_eq_self:
  IndLib L ==> !SS ls tele X. IndSpec_adm L SS ls X = X ==> IndSpec_reflBody L SS ls tele X = X
Proof
  rw[IndSpec_reflBody_def]
QED

(* Lean: Fragment.IndSpec.reflBody_mem_univ  IndCommon.lean:305 *)
Theorem IndSpec_reflBody_mem_univ:
  IndLib L ==> !SS ls tele X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    L.Mem (IndSpec_reflBody L SS ls tele X) (L.univv (IndSpec_u0 SS ls))
Proof
  rpt strip_tac >> rw[IndSpec_reflBody_def] >> simp[IndSpec_adm_mem_univ]
QED

(* Lean: Fragment.IndSpec.memberIdx  IndCommon.lean:311 *)
Definition IndSpec_memberIdx_def:
  IndSpec_memberIdx L SS M ls (N : NestInfo) ps = IndSpec_idxVals L SS M ls (envP L ps) N.idx
End

(* Lean: Fragment.IndSpec.psK  IndCommon.lean:315 *)
Definition IndSpec_psK_def:
  IndSpec_psK L SS M ls N ps X = REVERSE (IndSpec_classArgsV L SS M ls N ps X)
End

(* Lean: Fragment.IndSpec.nKS  IndCommon.lean:320 *)
Definition IndSpec_nKS_def:
  IndSpec_nKS (SS : IndSpec) = case SS.nest of SOME N => NestInfo_nK N | NONE => 0
End

(* Lean: Fragment.IndSpec.tagOf  IndCommon.lean:328 *)
Definition IndSpec_tagOf_def:
  IndSpec_tagOf SS j = IndSpec_nKS SS + j
End

(* Lean: Fragment.IndSpec.ctorVal  IndCommon.lean:330 *)
Definition IndSpec_ctorVal_def:
  IndSpec_ctorVal (L : 'V lib) SS ls j fs =
    if IndSpec_z SS ls then L.pt else L.tag (IndSpec_tagOf SS j) (L.tuple (REVERSE fs))
End

(* Lean: Fragment.IndSpec.fieldVal  IndCommon.lean:333 *)
Definition IndSpec_fieldVal_def:
  IndSpec_fieldVal (L : 'V lib) fs k = List_getD fs (LENGTH fs - 1 - k) L.pt
End

(* Lean: Fragment.IndSpec.earlier  IndCommon.lean:336 *)
Definition IndSpec_earlier_def:
  IndSpec_earlier (fs : 'V list) k = DROP (LENGTH fs - k) fs
End

(* Lean: Fragment.IndSpec.fieldVal_cons  IndCommon.lean:338 *)
Theorem IndSpec_fieldVal_cons:
  IndLib L ==> !v fs k. k < LENGTH fs ==>
    IndSpec_fieldVal L (v :: fs) k = IndSpec_fieldVal L fs k
Proof
  rpt strip_tac >>
  `SUC (LENGTH fs) - 1 - k = SUC (LENGTH fs - 1 - k)` by decide_tac >>
  simp[IndSpec_fieldVal_def, List_getD_def, oEL_def]
QED

(* Lean: Fragment.IndSpec.earlier_cons  IndCommon.lean:344 *)
Theorem IndSpec_earlier_cons:
  !v fs k. k <= LENGTH fs ==> IndSpec_earlier (v :: fs) k = IndSpec_earlier fs k
Proof
  rpt strip_tac >>
  `SUC (LENGTH fs) - k = SUC (LENGTH fs - k)` by decide_tac >>
  simp[IndSpec_earlier_def, DROP_def]
QED

(* Lean: Fragment.IndSpec.NoRecDep  IndCommon.lean:348 *)
Definition IndSpec_NoRecDep_def:
  IndSpec_NoRecDep (SS : IndSpec) <=>
    !c. MEM c SS.toIndBase.ctors ==> !i f. oEL i c.fields = SOME f ==>
      IndSpec_fieldNoRecDep (DROP (i + 1) c.fields) f
End

(* Lean: Fragment.IndSpec.NoCont  IndCommon.lean:352 *)
Definition IndSpec_NoCont_def:
  IndSpec_NoCont (SS : IndSpec) <=>
    !c. MEM c SS.toIndBase.ctors ==> !f. MEM f c.fields ==> ~Field_isCont f
End

(* Lean: Fragment.IndSpec.minorAt  IndCommon.lean:354 *)
Definition IndSpec_minorAt_def:
  IndSpec_minorAt (L : 'V lib) SS mins j = List_getD mins (IndSpec_n SS - 1 - j) L.pt
End

(* Lean: Fragment.IndSpec.noCont_absurd  IndCommon.lean:356 *)
Theorem IndSpec_noCont_absurd:
  !SS c. IndSpec_NoCont SS ==> MEM c SS.toIndBase.ctors ==> !i.
    oEL i c.fields = SOME Field_container ==> F
Proof
  rw[IndSpec_NoCont_def, oEL_EQ_EL] >>
  metis_tac[EL_MEM, Field_isCont_def]
QED
