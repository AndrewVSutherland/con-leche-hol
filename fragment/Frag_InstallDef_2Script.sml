Theory Frag_InstallDef_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1
  Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7 Frag_Sound_8
  Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13 Frag_Sound_14 Frag_Sound_15
  Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3 Frag_InstallDef_1

(* Lean: Fragment.consts_agree  InstallDef.lean:258 *)
Theorem consts_agree:
  !(M : Name -> num list -> 'V) M' env ps e. Expr_Scoped env ps 0 e ==>
    (!d. IS_SOME (Env_findQ env d) ==> !ls. M d ls = M' d ls) ==>
    !us d. MEM d (Expr_consts (Expr_instL ps us e)) ==> !ls. M d ls = M' d ls
Proof
  rw[Expr_Scoped_def, Expr_consts_instL] >> metis_tac[]
QED

(* Lean: Fragment.EnvModel.transport  InstallDef.lean:268 *)
Theorem EnvModel_transport:
  !(L : 'V lib) env M. IndLib L ==> EnvModel L env M ==> Env_Scoped env ==>
    !M'. (!c. IS_SOME (Env_findQ env c) ==> !ls. M c ls = M' c ls) ==>
      EnvModel L env M'
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!c ci. Env_findQ env c = SOME ci ==> !ls. M c ls = M' c ls`
    by (rpt strip_tac >> first_x_assum match_mp_tac >> simp[]) >>
  `!ps e. Expr_Scoped env ps 0 e ==>
      !d. MEM d (Expr_consts e) ==> !ls. M d ls = M' d ls`
    by (rw[Expr_Scoped_def] >> metis_tac[]) >>
  `!ps e. Expr_Scoped env ps 0 e ==> !phi rho ls.
      (WellDenoted L M phi rho (Expr_instL ps ls e) <=>
       WellDenoted L M' phi rho (Expr_instL ps ls e)) /\
      interp L M phi rho (Expr_instL ps ls e) =
      interp L M' phi rho (Expr_instL ps ls e)` by
    (rpt strip_tac >>
     FIRST [irule WellDenoted_consts, irule interp_consts] >>
     simp[Expr_consts_instL] >> metis_tac[]) >>
  fs[EnvModel_def, Env_Scoped_def] >>
  rpt conj_tac >> rpt (FIRST [gen_tac, disch_tac])
  >- metis_tac[]
  >- metis_tac[]
  >> FIRST (map (irule o SIMP_RULE bool_ss [Expr_consts_instL])
        [RecRuleLaw_congr, RecRuleLawN_congr, IndFibLaw_congr,
         RecRuleSlotLaw_congr, RecRuleLawK_congr]) >> simp[] >>
  qexists_tac `M` >> simp[] >> rpt conj_tac >> metis_tac[]
QED

(* Lean: Fragment.defVal  InstallDef.lean:313 *)
Definition defVal_def:
  defVal (L : 'V lib) M (ci : ConstInfo) v ls =
    interp L M (valOf ci.lparams ls) (base L) v
End

(* Lean: Fragment.defVal_eq  InstallDef.lean:318 *)
Theorem defVal_eq:
  !(L : 'V lib) env ci v M M'. IndLib L ==> Expr_Scoped env ci.lparams 0 v ==>
    (!d. IS_SOME (Env_findQ env d) ==> !ls. M d ls = M' d ls) ==>
    !phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
      defVal L M ci v (MAP (Level_eval phi) ls) =
      interp L M' phi rho (Expr_instL ci.lparams ls v)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  fs[Expr_Scoped_def] >>
  simp[defVal_def, interp_instL] >>
  `!d. MEM d (Expr_consts v) ==> !ls. M d ls = M' d ls` by metis_tac[] >>
  `interp L M (valOf ci.lparams (MAP (Level_eval phi) ls)) (base L) v =
   interp L M' (valOf ci.lparams (MAP (Level_eval phi) ls)) (base L) v`
    by (irule interp_consts >> simp[]) >>
  pop_assum SUBST1_TAC >>
  `interp L M' (valOf ci.lparams (MAP (Level_eval phi) ls)) (base L) v =
   interp L M' (Level_substVal phi ci.lparams ls) (base L) v`
    by (qspecl_then [`L`, `M'`, `valOf ci.lparams (MAP (Level_eval phi) ls)`,
                     `Level_substVal phi ci.lparams ls`, `ci.lparams`, `v`]
        mp_tac interp_lparams >> simp[valOf_map_eval]) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`L`, `M'`, `Level_substVal phi ci.lparams ls`, `0`, `v`]
    mp_tac interp_closedAt >> simp[]
QED

(* Lean: Fragment.Env.Scoped.add_def  InstallDef.lean:338 *)
Theorem Env_Scoped_add_def:
  !lo env c ci. LevelOracle lo ==> Env_Scoped env ==> DefOk lo env c ci ==>
    Env_Scoped (Env_add env c ci)
Proof
  rpt strip_tac >>
  qspecl_then [`lo`, `env`, `c`, `ci`] mp_tac DefOk_type_scoped >>
  qspecl_then [`lo`, `env`, `c`, `ci`] mp_tac DefOk_value_scoped >>
  simp[] >> rpt disch_tac >>
  fs[DefOk_def] >>
  irule Env_Scoped_add >> simp[ConstInfo_valueQ_def, ConstKind_valueQ_def]
QED
