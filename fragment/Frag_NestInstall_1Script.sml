Theory Frag_NestInstall_1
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
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17
  Frag_NestIota_18 Frag_NestIota_19

(* Lean: Fragment.IndSpec.install_eq_installN  NestInstall.lean:35 *)
Theorem IndSpec_install_eq_installN:
  !lo env SS N. LevelOracle lo ==> IndSpec_OkN lo SS N env ==>
    IndSpec_install SS env = IndSpec_installN SS N env
Proof
  rpt strip_tac >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  simp[IndSpec_install_def]
QED

(* Lean: Fragment.IndSpec.stored_ctor_of_envCtors  NestInstall.lean:40 *)
Theorem IndSpec_stored_ctor_of_envCtors:
  !lo env SS N. LevelOracle lo ==> Env_Scoped env ==> IndSpec_OkN lo SS N env ==>
    !c ci nP nM nMin nI rules.
      Env_findQ (IndSpec_envCtors SS env) c = SOME ci ==>
      ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
      !rl. MEM rl rules ==> IS_SOME (Env_findQ env rl.ctor)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by
    metis_tac[IndSpec_OkN_nodup_ctors] >>
  qpat_x_assum `Env_findQ (IndSpec_envCtors _ _) _ = _` mp_tac >>
  simp[IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >>
  Cases_on `IndSpec_ctorOfQ SS c` >> simp[]
  >- (IF_CASES_TAC >> simp[] >> strip_tac >> gvs[IndSpec_indInfo_def] >>
      fs[Env_Scoped_def] >> metis_tac[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >> gvs[IndSpec_ctorInfo_def]
QED

Theorem nest_install_old_ctor_lookup:
  !lo SS env N c ci nP nM nMin nI rules rl cij.
    LevelOracle lo ==> Env_Scoped env ==> IndSpec_OkN lo SS N env ==>
    Env_findQ (IndSpec_envCtors SS env) c = SOME ci ==>
    ci.kind = ConstKind_recursor nP nM nMin nI rules ==> MEM rl rules ==>
    Env_findQ (IndSpec_installN SS N env) rl.ctor = SOME cij ==>
    Env_findQ (IndSpec_envCtors SS env) rl.ctor = SOME cij
Proof
  rpt strip_tac >>
  `IS_SOME (Env_findQ env rl.ctor)` by metis_tac[IndSpec_stored_ctor_of_envCtors] >>
  `!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
        MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE` by
    metis_tac[IndSpec_OkN_fresh] >>
  `Env_findQ env N.aux = NONE /\ Env_findQ env SS.toIndBase.recName = NONE` by fs[] >>
  `rl.ctor <> N.aux /\ rl.ctor <> SS.toIndBase.recName` by
    metis_tac[Env_ne_of_isSome_findQ] >>
  fs[IndSpec_installN_findQ]
QED

Theorem nest_install_main_ctor_lookup:
  !lo SS env N j c. LevelOracle lo ==> IndSpec_OkN lo SS N env ==>
    oEL j SS.toIndBase.ctors = SOME c ==>
    Env_findQ (IndSpec_installN SS N env) c.name = SOME (IndSpec_ctorInfo SS c)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by
    metis_tac[IndSpec_OkN_nodup_ctors] >>
  `c.name <> N.aux /\ c.name <> SS.toIndBase.recName` by
    metis_tac[IndSpec_OkN_ctor_ne_aux, IndSpec_OkN_ctor_ne_rec] >>
  `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
  fs[IndSpec_installN_findQ, IndSpec_envCtors_findQ]
QED

Theorem nest_install_aux_ctor_lookup:
  !(L:'V lib) lo SS env N M j c. IndLib L /\ LevelOracle lo ==>
    BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
    oEL j N.K.ctors = SOME c ==>
    Env_findQ (IndSpec_installN SS N env) c.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) c)
Proof
  rpt strip_tac >>
  `Env_findQ env c.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) c)` by
    metis_tac[IndSpec_K_law] >>
  metis_tac[IndSpec_findQ_mono_installN, IndSpec_OkN_fresh]
QED

Theorem nest_install_rec_kinds:
  (IndSpec_recInfoN SS N).kind = ConstKind_recursor (IndSpec_nP SS) 2
      (IndSpec_n SS + NestInfo_nK N) (IndSpec_nI SS) (IndSpec_rulesN SS N) /\
  (IndSpec_rec1Info SS N).kind = ConstKind_recursor (IndSpec_nP SS) 2
      (IndSpec_n SS + NestInfo_nK N) 0 (IndSpec_rules1 SS N) /\
  (IndSpec_ctorInfo (NestInfo_KS N) c).kind =
    ConstKind_ctor N.K.name (NestInfo_nPK N) (LENGTH c.fields)
Proof
  simp[IndSpec_recInfoN_def, IndSpec_rec1Info_def, IndSpec_ctorInfo_def,
       IndSpec_nP_def, NestInfo_KS_def, NestInfo_nPK_def, IndBase_spec_def]
QED

(* Lean: Fragment.IndSpec.mInstallN  NestInstall.lean:54 *)
Theorem IndSpec_mInstallN:
  !(L : 'V lib) lo env SS N. IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
    !M. BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
      EnvModel L (IndSpec_install SS env) (IndSpec_M3N L SS M N)
Proof
  let
    (* Preserve the order of the recursor argument-count sums. *)
    val gs0 = simpLib.global_simp_tac
      {elimvars = true, strip = true, droptrues = true, oldestfirst = true} (srw_ss())
    val split_lookup =
      rpt gen_tac >>
      CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [IndSpec_installN_findQ])) >>
      rpt IF_CASES_TAC >> rpt (gen_tac ORELSE disch_tac)
    fun old_field i =
      qpat_assum `EnvModel _ _ _`
        (fn th => metis_tac [List.nth (CONJUNCTS (REWRITE_RULE [EnvModel_def] th), i)])
  in
    rpt strip_tac >>
    `IndSpec_install SS env = IndSpec_installN SS N env` by
      metis_tac[IndSpec_install_eq_installN] >>
    `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
      metis_tac[IndSpec_mCtorsN] >>
    ONCE_ASM_REWRITE_TAC [] >> PURE_REWRITE_TAC[EnvModel_def] >> rpt conj_tac
    >- (split_lookup >> gs0[]
        >- metis_tac[IndSpec_type_ok_rec1]
        >- metis_tac[IndSpec_type_ok_recN] >>
        old_field 0)
    >- (split_lookup
        >- gs0[ConstInfo_valueQ_def, nest_install_rec_kinds, ConstKind_valueQ_def]
        >- gs0[ConstInfo_valueQ_def, nest_install_rec_kinds, ConstKind_valueQ_def] >>
        old_field 1)
    >- (split_lookup >>
        gs0[nest_install_rec_kinds]
        >- (drule IndSpec_mem_rules1 >> strip_tac >> gs0[])
        >- (drule IndSpec_mem_rulesN >> strip_tac >> gs0[] >>
            rename1 `oEL j SS.toIndBase.ctors = SOME ctor` >>
            `Env_findQ (IndSpec_installN SS N env) ctor.name = SOME (IndSpec_ctorInfo SS ctor)` by
              metis_tac[nest_install_main_ctor_lookup] >>
            gs0[] >> metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_rec_rule_lawN]) >>
        `Env_findQ (IndSpec_envCtors SS env) rl.ctor = SOME cij` by
          metis_tac[nest_install_old_ctor_lookup] >> old_field 2)
    >- (split_lookup >>
        gs0[nest_install_rec_kinds]
        >- (drule IndSpec_mem_rules1 >> strip_tac >> gs0[] >>
            rename1 `oEL j N.K.ctors = SOME ctor` >>
            `Env_findQ (IndSpec_installN SS N env) ctor.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) ctor)` by
              metis_tac[nest_install_aux_ctor_lookup] >>
            gs0[nest_install_rec_kinds] >> metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_rec_rule_law1N])
        >- (drule IndSpec_mem_rulesN >> strip_tac >> gs0[]) >>
        `Env_findQ (IndSpec_envCtors SS env) rl.ctor = SOME cij` by
          metis_tac[nest_install_old_ctor_lookup] >> old_field 3)
    >- (split_lookup >>
        gs0[nest_install_rec_kinds] >> old_field 4)
    >- (split_lookup >>
        gs0[nest_install_rec_kinds]
        >- (drule IndSpec_mem_rules1 >> strip_tac >> gs0[] >>
            rename1 `oEL j N.K.ctors = SOME ctor` >>
            `Env_findQ (IndSpec_installN SS N env) ctor.name = SOME (IndSpec_ctorInfo (NestInfo_KS N) ctor)` by
              metis_tac[nest_install_aux_ctor_lookup] >>
            gs0[] >> metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_rec_rule_slot1N])
        >- (drule IndSpec_mem_rulesN >> strip_tac >> gs0[] >>
            rename1 `oEL j SS.toIndBase.ctors = SOME ctor` >>
            `Env_findQ (IndSpec_installN SS N env) ctor.name = SOME (IndSpec_ctorInfo SS ctor)` by
              metis_tac[nest_install_main_ctor_lookup] >>
            gs0[] >> metis_tac[SIMP_RULE (srw_ss()) [] IndSpec_rec_rule_slotN]) >>
        `Env_findQ (IndSpec_envCtors SS env) rl.ctor = SOME cij` by
          metis_tac[nest_install_old_ctor_lookup] >> old_field 5) >>
    split_lookup >>
    gs0[nest_install_rec_kinds]
    >- (drule IndSpec_mem_rules1 >> strip_tac >> gs0[])
    >- (drule IndSpec_mem_rulesN >> strip_tac >> gs0[]) >>
    old_field 6
  end
QED

(* Lean: Fragment.IndSpec.blocksN  NestInstall.lean:207 *)
Theorem IndSpec_blocksN:
  !(L : 'V lib) lo env SS N M. IndLib L /\ LevelOracle lo ==>
    BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
    !KK ci nP nI cs spec. Env_findQ (IndSpec_install SS env) KK = SOME ci ==>
      ci.kind = ConstKind_induct nP nI cs spec ==>
      IndSpec_BlockLaw L spec (IndSpec_install SS env) (IndSpec_M3N L SS M N)
Proof
  rpt strip_tac >>
  `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by
    metis_tac[IndSpec_OkN_nodup_ctors] >>
  `ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
      MAP (\c. c.name) SS.toIndBase.ctors)` by metis_tac[IndSpec_OkN_nodup] >>
  `!n. MEM n (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
      MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env n = NONE` by
    metis_tac[IndSpec_OkN_fresh] >>
  `!c. MEM c SS.toIndBase.ctors ==> Env_findQ (IndSpec_envInd SS env) c.name = NONE` by
    (rpt strip_tac >>
     `MEM c.name (MAP (\c. c.name) SS.toIndBase.ctors)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `c.name <> SS.toIndBase.name` by (fs[] >> metis_tac[]) >>
     simp[IndSpec_envInd_findQ]) >>
  `IndSpec_ctorOfQ SS SS.toIndBase.recName = NONE` by metis_tac[IndSpec_OkN_ctorOfQ_rec] >>
  `IndSpec_ctorOfQ SS N.aux = NONE` by metis_tac[IndSpec_OkN_ctorOfQ_aux] >>
  `Env_findQ (IndSpec_envCtors SS env) SS.toIndBase.recName = NONE` by
    (simp[IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >> fs[] >> metis_tac[]) >>
  `Env_findQ (Env_add (IndSpec_envCtors SS env) SS.toIndBase.recName
      (IndSpec_recInfoN SS N)) N.aux = NONE` by
    (`N.aux <> SS.toIndBase.recName` by (fs[] >> metis_tac[]) >>
     simp[Env_findQ_add_of_ne, IndSpec_envCtors_findQ, IndSpec_envInd_findQ] >>
     fs[] >> metis_tac[]) >>
  `AgreeOn env M (IndSpec_M3N L SS M N)` by metis_tac[IndSpec_agree_M3N] >>
  qpat_x_assum `Env_findQ (IndSpec_install _ _) _ = _` mp_tac >>
  simp[IndSpec_install_def, IndSpec_installN_findQ] >>
  IF_CASES_TAC >- (strip_tac >> gvs[IndSpec_rec1Info_def]) >>
  IF_CASES_TAC >- (strip_tac >> gvs[IndSpec_recInfoN_def]) >>
  simp[IndSpec_envCtors_findQ] >> Cases_on `IndSpec_ctorOfQ SS KK` >> simp[]
  >- (simp[IndSpec_envInd_findQ] >> IF_CASES_TAC
      >- (strip_tac >> gvs[IndSpec_indInfo_def, IndSpec_BlockLaw_def]) >>
      strip_tac >>
      `IndSpec_BlockLaw L spec env M` by metis_tac[BlockModel_def] >>
      `IndSpec_BlockLaw L spec env (IndSpec_M3N L SS M N)` by
        metis_tac[IndSpec_BlockLaw_transport] >>
      `IndSpec_BlockLaw L spec (IndSpec_envInd SS env) (IndSpec_M3N L SS M N)` by
        (simp[IndSpec_envInd_def] >> irule IndSpec_BlockLaw_add >> simp[]) >>
      `IndSpec_BlockLaw L spec (IndSpec_envCtors SS env) (IndSpec_M3N L SS M N)` by
        (simp[IndSpec_envCtors_def] >> irule IndSpec_BlockLaw_foldl >> simp[]) >>
      simp[IndSpec_installN_def] >> irule IndSpec_BlockLaw_add >> simp[] >>
      irule IndSpec_BlockLaw_add >> simp[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >> gvs[IndSpec_ctorInfo_def]
QED

(* Lean: Fragment.install_nest  NestInstall.lean:256 *)
Theorem install_nest:
  !(L : 'V lib) lo env SS N. IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
    !M. BlockModel L env M ==> IndSpec_OkN lo SS N env ==>
      ?M'. BlockModel L (IndSpec_install SS env) M' /\
        (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
        M' = IndSpec_M3N L SS M N
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  qexists_tac `IndSpec_M3N L SS M N` >> simp[BlockModel_def] >>
  metis_tac[IndSpec_mInstallN, IndSpec_blocksN, IndSpec_agree_M3N, AgreeOn_def]
QED

(* Lean: Fragment.Env.Scoped.install_any  NestInstall.lean:266 *)
Theorem Env_Scoped_install_any:
  !lo env SS. LevelOracle lo ==> Env_Scoped env ==> IndOk lo env SS ==>
    Env_Scoped (IndSpec_install SS env)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `SS.nest` >> fs[IndOk_def] >>
  metis_tac[Env_Scoped_install, Env_Scoped_installN]
QED
