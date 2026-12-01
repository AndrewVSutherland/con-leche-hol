Theory Frag_InstallIota_5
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
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4

(* Lean: Fragment.IndSpec.fits_ruleCtx_split  InstallIota.lean:639 *)
Theorem IndSpec_fits_ruleCtx_split:
  !(L : 'V lib) env SS M phi rho c vs.
    IndLib L ==> EnvModel L env M ==>
    FitsVals L (IndSpec_M3 L SS M) phi rho (IndSpec_ruleCtx SS c) vs ==>
    ?fs mins m' ps. vs = fs ++ mins ++ [m'] ++ ps /\
      LENGTH fs = LENGTH c.fields /\ LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS
Proof
  rpt strip_tac >>
  `SetLib L` by
    (qpat_x_assum `IndLib L` mp_tac >>
     PURE_ONCE_REWRITE_TAC [IndLib_def] >>
     PURE_ONCE_REWRITE_TAC [UnivLib_def] >> strip_tac) >>
  qpat_x_assum `SetLib L` (fn th => drule (MATCH_MP FitsVals_length th)) >>
  rewrite_tac[IndSpec_length_ruleCtx] >> strip_tac >>
  `LENGTH (DROP (IndSpec_n SS) (DROP (LENGTH c.fields) vs)) =
     SUC (IndSpec_nP SS)` by (simp[LENGTH_DROP] >> decide_tac) >>
  Cases_on `DROP (IndSpec_n SS) (DROP (LENGTH c.fields) vs)` >>
  fs[] >>
  qexistsl_tac [`TAKE (LENGTH c.fields) vs`,
                `TAKE (IndSpec_n SS) (DROP (LENGTH c.fields) vs)`,
                `h`, `t`] >>
  conj_tac >-
    (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
     qpat_x_assum `DROP _ (DROP _ _) = _` (rewrite_tac o single o SYM) >>
     PURE_REWRITE_TAC [TAKE_DROP] >> REFL_TAC) >>
  `LENGTH c.fields <= LENGTH vs` by decide_tac >>
  `IndSpec_n SS <= LENGTH (DROP (LENGTH c.fields) vs)`
    by (simp[LENGTH_DROP] >> decide_tac) >>
  simp[LENGTH_TAKE]
QED
