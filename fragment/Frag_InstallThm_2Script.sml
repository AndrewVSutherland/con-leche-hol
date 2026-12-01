Theory Frag_InstallThm_2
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
  Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallThm_1

(* Lean: Fragment.IndSpec.BlockLaw_congr  InstallThm.lean:170 *)
Theorem IndSpec_BlockLaw_congr:
  IndLib L ==> !SS E1 E2 M. (!n. Env_findQ E1 n = Env_findQ E2 n) ==>
    IndSpec_BlockLaw L SS E1 M ==> IndSpec_BlockLaw L SS E2 M
Proof
  rewrite_tac[IndSpec_BlockLaw_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `SS.nest = NONE ==> _` (drule_then strip_assume_tac) >>
  `IndSpec_Scoped SS E2` by
    (irule IndSpec_Scoped_mono >> qexists_tac `E1` >> simp[]) >>
  qpat_assum `!n. Env_findQ E1 n = Env_findQ E2 n`
    (rewrite_tac o single o GSYM) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: Fragment.BlockModel.hide  InstallThm.lean:180 *)
Theorem BlockModel_hide:
  IndLib L ==> BlockModel L E M ==> !H. BlockModel L (Env_hide H E) M
Proof
  let
    fun found nm info =
      let
        val lookup = Parse.Term `Env_findQ (Env_hide H E) ^nm = SOME ^info`
        val target = Parse.Term `Env_findQ E ^nm = SOME ^info`
      in
        SUBGOAL_THEN target ASSUME_TAC >-
          (qpat_assum [QUOTE "", ANTIQUOTE lookup]
             (match_mp_tac o MATCH_MP findQ_hide_kind) >>
           strip_tac >> fs[ConstInfo_valueQ_def,ConstKind_valueQ_def])
      end
    val finish = first_assum (drule_all_then MATCH_ACCEPT_TAC)
    val takeCtor =
      qpat_x_assum `Env_findQ (Env_hide H E) rl.ctor = SOME cij`
        (strip_assume_tac o MATCH_MP Env_findQ_hide_eq_some)
  in
    strip_tac >> rewrite_tac[BlockModel_def,EnvModel_def] >> strip_tac >> gen_tac >>
    rpt conj_tac >> rpt (gen_tac ORELSE disch_tac)
    >- (drule Env_findQ_hide_eq_some >> strip_tac >>
        gvs[ConstInfo_hideIf_lparams,ConstInfo_hideIf_type] >>
        qpat_assum `!c ci. Env_findQ E c = SOME ci ==> !phi rho ls. _ ==> WellDenoted _ _ _ _ _ /\ _`
          (drule_then assume_tac) >> fs[])
    >- (found ``c:Name`` ``ci:ConstInfo`` >> finish)
    >- (found ``c:Name`` ``ci:ConstInfo`` >> takeCtor >>
        gvs[RecRuleLaw_hideIf] >> finish)
    >- (found ``c:Name`` ``ci:ConstInfo`` >>
        found ``(rl:RecRule).ctor`` ``cij:ConstInfo`` >> finish)
    >- (found ``II:Name`` ``ci:ConstInfo`` >> finish)
    >- (found ``c:Name`` ``ci:ConstInfo`` >> takeCtor >>
        gvs[RecRuleSlotLaw_hideIf] >> finish)
    >- (found ``c:Name`` ``ci:ConstInfo`` >> finish)
    >- (found ``KK:Name`` ``ci:ConstInfo`` >>
        drule IndSpec_BlockLaw_hide >> disch_then irule >> finish)
  end
QED

(* Lean: Fragment.BlockModel.congr  InstallThm.lean:218 *)
Theorem BlockModel_congr:
  IndLib L ==> BlockModel L E1 M ==> (!n. Env_findQ E1 n = Env_findQ E2 n) ==>
    BlockModel L E2 M
Proof
  strip_tac >> rewrite_tac[BlockModel_def] >> strip_tac >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `EnvModel L E1 M` mp_tac >>
      qpat_assum `!n. Env_findQ E1 n = Env_findQ E2 n`
        (fn eq => rewrite_tac[EnvModel_def,eq])) >>
  rpt (gen_tac ORELSE disch_tac) >>
  `Env_findQ E1 KK = SOME ci` by fs[] >>
  `IndSpec_BlockLaw L spec E1 M` by first_assum (drule_all_then MATCH_ACCEPT_TAC) >>
  drule_all_then MATCH_ACCEPT_TAC IndSpec_BlockLaw_congr
QED

(* Lean: Fragment.Env.Scoped.add_thm  InstallThm.lean:241 *)
Theorem Env_Scoped_add_thm:
  LevelOracle lo ==> Env_Scoped env ==> ThmOk lo env c ci v ==> Env_Scoped (Env_add env c ci)
Proof
  rw[ThmOk_def] >>
  irule Env_Scoped_add >>
  `Expr_Scoped env (ci with kind := ConstKind_defn v).lparams 0
    (ci with kind := ConstKind_defn v).type` by
    (irule DefOk_type_scoped >> metis_tac[]) >>
  fs[DefOk_def,ConstInfo_valueQ_def,ConstKind_valueQ_def]
QED

(* Lean: Fragment.install_thm  InstallThm.lean:249 *)
Theorem install_thm:
  IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
  !M. BlockModel L env M ==> ThmOk lo env c ci v ==>
    ?M'. BlockModel L (Env_add env c ci) M' /\
      (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
      (!ls. M' c ls = defVal L M <| lparams := ci.lparams; type := ci.type; kind := ConstKind_defn v |> v ls)
Proof
  rpt strip_tac >> fs[ThmOk_def] >>
  drule_all install_def' >> strip_tac >>
  qexists_tac `M'` >> simp[] >> conj_tac
  >- (`BlockModel L (Env_hide (\n. n = c)
        (Env_add env c (ci with kind := ConstKind_defn v))) M'` by
        (irule BlockModel_hide >> simp[]) >>
      qpat_assum `IndLib L` (fn il =>
        qpat_assum `BlockModel L (Env_hide _ _) M'`
          (match_mp_tac o MATCH_MP (MATCH_MP BlockModel_congr il))) >>
      simp[Env_findQ_hide,Env_findQ_add] >> gen_tac >> Cases_on `n = c`
      >- gvs[ConstInfo_hideIf_def,ConstInfo_hide_def,ConstInfo_component_equality] >>
      Cases_on `Env_findQ env n` >> simp[ConstInfo_hideIf_def]) >>
  `(ci with kind := ConstKind_defn v) =
    <|lparams := ci.lparams; type := ci.type; kind := ConstKind_defn v|>` by
    simp[ConstInfo_component_equality] >>
  qpat_x_assum `!vv. _ = ConstKind_defn vv ==> _` (qspec_then `v` mp_tac) >>
  simp[]
QED
