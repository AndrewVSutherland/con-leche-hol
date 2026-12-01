Theory Frag_InstallThm_1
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
  Frag_BlockModel_3 Frag_BlockModel_4

(* Lean: Fragment.ConstInfo.hide  InstallThm.lean:29 *)
Definition ConstInfo_hide_def:
  ConstInfo_hide (ci : ConstInfo) =
    case ci.kind of
      ConstKind_defn v => <| lparams := ci.lparams; type := ci.type; kind := ConstKind_assumed |>
    | _ => ci
End

(* Lean: Fragment.ConstInfo.hideIf  InstallThm.lean:36 *)
Definition ConstInfo_hideIf_def:
  ConstInfo_hideIf b ci = if b then ConstInfo_hide ci else ci
End

(* Lean: Fragment.Env.hide  InstallThm.lean:39 *)
Definition Env_hide_def:
  Env_hide H (env : Env) =
    <| consts := MAP (\(n, ci). (n, ConstInfo_hideIf (H n) ci)) env.consts |>
End

(* Lean: Fragment.ConstInfo.hideIf_cases  InstallThm.lean:48 *)
Theorem ConstInfo_hideIf_cases:
  !b ci. ConstInfo_hideIf b ci = ci \/
    ConstInfo_hideIf b ci = <| lparams := ci.lparams; type := ci.type; kind := ConstKind_assumed |>
Proof
  rpt gen_tac >> Cases_on `b` >> Cases_on `ci.kind` >>
  simp[ConstInfo_hideIf_def, ConstInfo_hide_def]
QED

(* Lean: Fragment.ConstInfo.hideIf_lparams  InstallThm.lean:57 *)
Theorem ConstInfo_hideIf_lparams:
  (ConstInfo_hideIf b ci).lparams = ci.lparams
Proof
  qspecl_then [`b`, `ci`] strip_assume_tac ConstInfo_hideIf_cases >> simp[]
QED

(* Lean: Fragment.ConstInfo.hideIf_type  InstallThm.lean:60 *)
Theorem ConstInfo_hideIf_type:
  (ConstInfo_hideIf b ci).type = ci.type
Proof
  qspecl_then [`b`, `ci`] strip_assume_tac ConstInfo_hideIf_cases >> simp[]
QED

(* Lean: Fragment.ConstInfo.hideIf_eq_of_ne  InstallThm.lean:63 *)
Theorem ConstInfo_hideIf_eq_of_ne:
  (ConstInfo_hideIf b ci).kind <> ConstKind_assumed ==> ConstInfo_hideIf b ci = ci
Proof
  qspecl_then [`b`, `ci`] strip_assume_tac ConstInfo_hideIf_cases >> simp[]
QED

(* Lean: Fragment.ConstInfo.hideIf_of_not_defn  InstallThm.lean:69 *)
Theorem ConstInfo_hideIf_of_not_defn:
  (!v. ci.kind <> ConstKind_defn v) ==> ConstInfo_hideIf b ci = ci
Proof
  Cases_on `b` >> Cases_on `ci.kind` >> simp[ConstInfo_hideIf_def, ConstInfo_hide_def]
QED

(* Lean: Fragment.Env.find?_hide  InstallThm.lean:80 *)
Theorem Env_findQ_hide:
  !H E n. Env_findQ (Env_hide H E) n = OPTION_MAP (ConstInfo_hideIf (H n)) (Env_findQ E n)
Proof
  rpt gen_tac >> Cases_on `E` >>
  simp[Env_hide_def, Env_findQ_def] >>
  rename1 `OPTION_MAP _ (ALOOKUP cs n)` >>
  Induct_on `cs` >> simp[ALOOKUP_def] >>
  gen_tac >> Cases_on `h` >> rw[ALOOKUP_def]
QED

(* Lean: Fragment.Env.find?_hide_eq_some  InstallThm.lean:100 *)
Theorem Env_findQ_hide_eq_some:
  Env_findQ (Env_hide H E) n = SOME ci' ==>
    ?ci. Env_findQ E n = SOME ci /\ ci' = ConstInfo_hideIf (H n) ci
Proof
  rw[Env_findQ_hide] >> Cases_on `Env_findQ E n` >> gvs[]
QED

(* Lean: Fragment.Env.isSome_find?_hide  InstallThm.lean:106 *)
Theorem Env_isSome_findQ_hide:
  IS_SOME (Env_findQ (Env_hide H E) n) = IS_SOME (Env_findQ E n)
Proof
  simp[Env_findQ_hide] >> Cases_on `Env_findQ E n` >> simp[]
QED

(* Lean: Fragment.Env.find?_hide_of_not_defn  InstallThm.lean:110 *)
Theorem Env_findQ_hide_of_not_defn:
  Env_findQ E n = SOME ci ==> (!v. ci.kind <> ConstKind_defn v) ==>
    Env_findQ (Env_hide H E) n = SOME ci
Proof
  simp[Env_findQ_hide, ConstInfo_hideIf_of_not_defn]
QED

(* Lean: Fragment.RecRuleLaw_hideIf  InstallThm.lean:119 *)
Theorem RecRuleLaw_hideIf:
  IndLib L ==> !x.
    (RecRuleLaw L M c ci a b d rl (ConstInfo_hideIf x cij) <=> RecRuleLaw L M c ci a b d rl cij)
Proof
  simp[RecRuleLaw_def, ConstInfo_hideIf_lparams, ConstInfo_hideIf_type]
QED

(* Lean: Fragment.RecRuleSlotLaw_hideIf  InstallThm.lean:128 *)
Theorem RecRuleSlotLaw_hideIf:
  IndLib L ==> !x.
    (RecRuleSlotLaw L M c ci a rl (ConstInfo_hideIf x cij) <=> RecRuleSlotLaw L M c ci a rl cij)
Proof
  simp[RecRuleSlotLaw_def, ConstInfo_hideIf_lparams, ConstInfo_hideIf_type]
QED

(* Lean: Fragment.find?_hide_kind  InstallThm.lean:147 *)
Theorem findQ_hide_kind:
  Env_findQ (Env_hide H E) n = SOME ci' ==> ci'.kind <> ConstKind_assumed ==>
    Env_findQ E n = SOME ci'
Proof
  metis_tac[Env_findQ_hide_eq_some, ConstInfo_hideIf_eq_of_ne]
QED

(* Lean: Fragment.kind_ne_of_recursor  InstallThm.lean:153 *)
Theorem kind_ne_of_recursor:
  ci.kind = ConstKind_recursor a b c d rs ==> ci.kind <> ConstKind_assumed
Proof
  simp[]
QED

Theorem Expr_Scoped_hide[local]:
  Expr_Scoped (Env_hide H E) ps k e <=> Expr_Scoped E ps k e
Proof
  simp[Expr_Scoped_def, Env_isSome_findQ_hide]
QED

Theorem IndSpec_fieldScoped_hide[local]:
  IndSpec_fieldScoped SS (Env_hide H E) k f <=> IndSpec_fieldScoped SS E k f
Proof
  Cases_on `f` >> simp[IndSpec_fieldScoped_def, Expr_Scoped_hide]
QED

Theorem IndSpec_Scoped_hide[local]:
  IndSpec_Scoped SS (Env_hide H E) <=> IndSpec_Scoped SS E
Proof
  simp[IndSpec_Scoped_def, IndSpec_NestScoped_def, IndSpec_fieldScoped_hide,
       Expr_Scoped_hide, Env_isSome_findQ_hide]
QED

(* Lean: Fragment.IndSpec.BlockLaw_hide  InstallThm.lean:159 *)
Theorem IndSpec_BlockLaw_hide:
  IndLib L ==> !SS E M H. IndSpec_BlockLaw L SS E M ==> IndSpec_BlockLaw L SS (Env_hide H E) M
Proof
  rw[IndSpec_BlockLaw_def, IndSpec_Scoped_hide] >> res_tac >> fs[]
  >- (irule Env_findQ_hide_of_not_defn >> simp[IndSpec_indInfo_def])
  >- (irule Env_findQ_hide_of_not_defn >> simp[IndSpec_ctorInfo_def])
QED
