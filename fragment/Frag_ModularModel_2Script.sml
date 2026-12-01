Theory Frag_ModularModel_2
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
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_Modular_1 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4
  Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3
  Frag_IndRec_1 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2
  Frag_NestSem_3 Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2
  Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1
  Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1
  Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7
  Frag_NestRead_8 Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5
  Frag_InstallInd_6 Frag_NestScope_1 Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1
  Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6
  Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1 Frag_IotaRead_1 Frag_IotaRead_2 Frag_IotaRead_3
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_InstallThm_1 Frag_InstallThm_2 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3
  Frag_NestIota_4 Frag_NestIota_5 Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9
  Frag_NestIota_10 Frag_NestIota_11 Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15
  Frag_NestIota_16 Frag_NestIota_17 Frag_NestIota_18 Frag_NestIota_19 Frag_NestInstall_1 Frag_NestIotaRead_1
  Frag_NestIotaRead_2 Frag_NestIotaRead_3 Frag_NestIotaRead_4 Frag_Holds_1 Frag_ModularModel_1

Triviality block_lookup_append:
  Env_findQ (Decl_apply d EE) n =
    case ALOOKUP (Decl_stores d) n of
      NONE => Env_findQ EE n
    | SOME ci => SOME ci
Proof
  simp[Once Decl_apply_eq, Env_findQ_def] >>
  CASE_TAC >> simp[lookup_append_of_none, lookup_append_of_some]
QED

Triviality block_proofs_old:
  IndLib L /\ Env_Scoped EE /\ ProofsPt L EE M /\ AgreeOn EE M' M /\
  Env_findQ EE n = SOME ci /\ ConstInfo_IsStmt ci /\ PropType L M' ci ==>
  M' n = dflt L
Proof
  strip_tac >>
  `Expr_Scoped EE ci.lparams 0 ci.type` by metis_tac[Env_Scoped_def] >>
  `PropType L M' ci <=> PropType L M ci` by metis_tac[PropType_congr] >>
  `M' n = M n` by (simp[FUN_EQ_THM] >> fs[AgreeOn_def]) >>
  metis_tac[ProofsPt_def]
QED

Triviality block_proofs_single:
  IndLib L /\ LevelOracle lo /\ Env_Scoped EE /\ BlockModel L EE M /\
  ProofsPt L EE M /\ AgreeOn EE M' M /\ Decl_stores d = [(c,ci)] /\
  DefOk lo EE c (ci with kind := ConstKind_defn v) /\
  (!ls. M' c ls = defVal L M (ci with kind := ConstKind_defn v) v ls) ==>
  ProofsPt L (Decl_apply d EE) M'
Proof
  strip_tac >> rw[ProofsPt_def] >>
  Cases_on `n = c` >-
   (gvs[block_lookup_append, ALOOKUP_def] >>
    `Expr_Scoped EE ci.lparams 0 ci.type` by
      (drule_all DefOk_type_scoped >> simp[]) >>
    `PropType L M' (ci with kind := ConstKind_defn v)` by fs[PropType_def] >>
    `PropType L M (ci with kind := ConstKind_defn v)` by
      (mp_tac (Q.SPECL [`L`,`EE`,`M'`,`M`,`ci with kind := ConstKind_defn v`]
         PropType_congr) >> simp[]) >>
    `EnvModel L EE M` by fs[BlockModel_def] >>
    `!ls. defVal L M (ci with kind := ConstKind_defn v) v ls = L.pt` by
      (irule defVal_eq_pt >> simp[] >> metis_tac[]) >>
    simp[FUN_EQ_THM, dflt_def]) >>
  gvs[block_lookup_append, ALOOKUP_def] >> metis_tac[block_proofs_old]
QED

Triviality block_holds_single:
  IndLib L /\ Env_Scoped EE /\ Holds L EE M /\ AgreeOn EE M' M /\
  BlockModel L (Decl_apply d EE) M' /\ Decl_stores d = [(c,ci)] /\
  ConstInfo_IsStmt ci ==> Holds L (Decl_apply d EE) M'
Proof
  strip_tac >>
  `AgreeOn EE M M'` by (fs[AgreeOn_def] >> metis_tac[]) >>
  irule Holds_apply >> simp[ALOOKUP_def, AllCaseEqs()] >> conj_tac
  >- (rpt strip_tac >> gvs[] >>
      irule EnvModel_modelOf >> simp[] >> conj_tac
      >- (fs[ConstInfo_IsStmt_def] >> metis_tac[ConstKind_distinct]) >>
      qexists_tac `Decl_apply d EE` >>
      gvs[BlockModel_def, block_lookup_append, ALOOKUP_def]) >>
  metis_tac[]
QED

Triviality block_proofs_ind:
  IndLib L /\ Env_Scoped EE /\ ProofsPt L EE M /\ AgreeOn EE M' M ==>
  ProofsPt L (Decl_apply (Decl_ind SS) EE) M'
Proof
  strip_tac >> rw[ProofsPt_def] >>
  Cases_on `ALOOKUP (Decl_stores (Decl_ind SS)) n` >>
  fs[block_lookup_append] >-
    metis_tac[block_proofs_old] >>
  metis_tac[ind_stores_not_stmt]
QED

Triviality block_step_scoped:
  LevelOracle lo /\ Env_Scoped EE /\ Decl_Ok lo EE d ==>
  Env_Scoped (Decl_apply d EE)
Proof
  Cases_on `d` >> simp[Decl_Ok_def, Decl_apply_def] >>
  metis_tac[Env_Scoped_add_def, Env_Scoped_add_thm, Env_Scoped_install_any]
QED

Triviality block_step:
  IndLib L /\ LevelOracle lo /\ Env_Scoped EE /\ Decl_Ok lo EE d /\
  BlockModel L EE M /\ ProofsPt L EE M /\ Holds L EE M ==>
  ?M'. BlockModel L (Decl_apply d EE) M' /\ AgreeOn EE M' M /\
       ProofsPt L (Decl_apply d EE) M' /\ Holds L (Decl_apply d EE) M'
Proof
  Cases_on `d` >> simp[Decl_Ok_def] >> rpt strip_tac
  >~ [`Decl_defn c ci`] >-
   (drule_all_then strip_assume_tac install_def' >>
    `?v. ci.kind = ConstKind_defn v` by fs[DefOk_def] >>
    `ci with kind := ConstKind_defn v = ci` by simp[ConstInfo_component_equality] >>
    `Decl_stores (Decl_defn c ci) = [(c,ci)]` by
      simp[Decl_stores_def, Decl_apply_def, Env_add_def, Env_empty_def] >>
    qexists_tac `M'` >>
    `BlockModel L (Decl_apply (Decl_defn c ci) EE) M'` by simp[Decl_apply_def] >>
    `AgreeOn EE M' M` by simp[AgreeOn_def] >> asm_simp_tac bool_ss [] >>
    conj_tac >- (irule block_proofs_single >> metis_tac[]) >>
    irule block_holds_single >> metis_tac[ConstInfo_IsStmt_def])
  >~ [`Decl_thm c ci v`] >-
   (drule_all_then strip_assume_tac install_thm >> fs[ThmOk_def] >>
    `ci with kind := ConstKind_defn v =
       <|lparams := ci.lparams; type := ci.type; kind := ConstKind_defn v|>` by
       simp[ConstInfo_component_equality] >>
    `Decl_stores (Decl_thm c ci v) = [(c,ci)]` by
      simp[Decl_stores_def, Decl_apply_def, Env_add_def, Env_empty_def] >>
    qexists_tac `M'` >>
    `BlockModel L (Decl_apply (Decl_thm c ci v) EE) M'` by simp[Decl_apply_def] >>
    `AgreeOn EE M' M` by simp[AgreeOn_def] >> asm_simp_tac bool_ss [] >>
    conj_tac >- (irule block_proofs_single >> metis_tac[]) >>
    irule block_holds_single >> metis_tac[ConstInfo_IsStmt_def])
  >~ [`Decl_ind SS`] >-
   (drule_all_then strip_assume_tac install_ind_holds >>
    qexists_tac `M'` >>
    `BlockModel L (Decl_apply (Decl_ind SS) EE) M'` by simp[Decl_apply_def] >>
    `AgreeOn EE M' M` by simp[AgreeOn_def] >> asm_simp_tac bool_ss [] >>
    conj_tac >- (irule block_proofs_ind >> metis_tac[]) >>
    irule Holds_apply >> simp[] >> qexists_tac `M` >> fs[AgreeOn_def] >> metis_tac[])
QED

(* Lean: Fragment.Checks.blockModel  ModularModel.lean:258 *)
Theorem Checks_blockModel:
  !L lo EE ds. IndLib L /\ LevelOracle lo ==> Checks lo EE ds ==> Env_Scoped EE ==>
    !M. BlockModel L EE M ==> ProofsPt L EE M ==> Holds L EE M ==>
      ?M'. BlockModel L (applyAll ds EE) M' /\
           (!n. IS_SOME (Env_findQ EE n) ==> !ls. M' n ls = M n ls) /\
           ProofsPt L (applyAll ds EE) M' /\ Holds L (applyAll ds EE) M'
Proof
  rpt gen_tac >> strip_tac >> map_every qid_spec_tac [`ds`, `EE`] >>
  ho_match_mp_tac Checks_ind >> simp[applyAll_def] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `M` >> simp[]) >>
  rpt strip_tac >>
  `Env_Scoped (Decl_apply d EE)` by metis_tac[block_step_scoped] >>
  drule_all_then strip_assume_tac block_step >>
  qpat_x_assum `Env_Scoped (Decl_apply d EE) ==> _` mp_tac >>
  impl_tac >- simp[] >> disch_then (qspec_then `M'` mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >> impl_tac >- simp[] >>
  strip_tac >> rename1 `Holds L (applyAll ds (Decl_apply d EE)) M''` >>
  qexists_tac `M''` >> simp[] >>
  metis_tac[AgreeOn_def, isSome_findQ_apply]
QED
