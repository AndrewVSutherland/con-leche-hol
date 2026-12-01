Theory Frag_Install_1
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
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8

Theorem install_stored_rec_lookup:
  ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors) ==>
  Env_findQ (IndSpec_envCtors SS env) c = SOME ci ==>
  ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
  Env_findQ env c = SOME ci
Proof
  rpt strip_tac >>
  `Env_findQ (IndSpec_envCtors SS env) c =
    (case IndSpec_ctorOfQ SS c of
       SOME (j,d) => SOME (IndSpec_ctorInfo SS d)
     | NONE => Env_findQ (IndSpec_envInd SS env) c)` by
    metis_tac[IndSpec_envCtors_findQ] >>
  Cases_on `IndSpec_ctorOfQ SS c` >> gvs[]
  >- (simp[IndSpec_envInd_findQ] >>
      Cases_on `c = SS.toIndBase.name` >> gvs[IndSpec_envInd_findQ, IndSpec_indInfo_def]) >>
  PairCases_on `x` >> gvs[IndSpec_ctorInfo_def]
QED

Theorem install_stored_rule_lookup:
  SS.nest = NONE ==> Env_Scoped env ==>
  ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors) ==>
  Env_findQ env SS.toIndBase.recName = NONE ==>
  Env_findQ (IndSpec_envCtors SS env) c = SOME ci ==>
  ci.kind = ConstKind_recursor nP nM nMin nI rules ==> MEM rl rules ==>
  Env_findQ (IndSpec_install SS env) rl.ctor =
    Env_findQ (IndSpec_envCtors SS env) rl.ctor
Proof
  rpt strip_tac >>
  `Env_findQ env c = SOME ci` by metis_tac[install_stored_rec_lookup] >>
  `IS_SOME (Env_findQ env rl.ctor)` by metis_tac[Env_Scoped_def] >>
  `rl.ctor <> SS.toIndBase.recName` by metis_tac[Env_ne_of_isSome_findQ] >>
  imp_res_tac IndSpec_install_findQ >> simp[]
QED

Theorem install_new_ctor_lookup:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> SS.nest = NONE ==>
  oEL j SS.toIndBase.ctors = SOME d ==>
  Env_findQ (IndSpec_install SS env) d.name = SOME (IndSpec_ctorInfo SS d)
Proof
  rpt strip_tac >>
  `d.name <> SS.toIndBase.recName` by metis_tac[IndSpec_Ok_ctor_ne_rec] >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by
    metis_tac[IndSpec_Ok_nodup_ctors] >>
  `IndSpec_ctorOfQ SS d.name = SOME (j,d)` by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
  imp_res_tac IndSpec_install_findQ >>
  imp_res_tac IndSpec_envCtors_findQ >> simp[]
QED

Theorem install_single_ctor_index:
  oEL j [d] = SOME d' ==> j = 0 /\ d' = d
Proof
  Cases_on `j` >> simp[oEL_THM]
QED

(* Lean: Fragment.IndSpec.mInstall  Install.lean:45 *)
Theorem IndSpec_mInstall:
  !(L : 'V lib) lo env SS. IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
      EnvModel L (IndSpec_install SS env) (IndSpec_M3 L SS M)
Proof
  let
    val open_field = rpt (gen_tac ORELSE disch_tac)
    fun split_lookup name =
      drule IndSpec_install_findQ >> disch_then (fn lookup =>
        qpat_x_assum [QUOTE ("Env_findQ (IndSpec_install SS env) " ^ name ^ " = SOME _")]
          (assume_tac o REWRITE_RULE [lookup])) >>
      Cases_on [QUOTE (name ^ " = SS.toIndBase.recName")] >> gvs[]
    fun apply_law th = drule_all th >> simp[]
    fun use_mCtors k =
      qpat_x_assum `EnvModel L (IndSpec_envCtors SS env) _`
        (fn th => apply_law (List.nth (CONJUNCTS (REWRITE_RULE [EnvModel_def] th), k)))
    fun stored_rule k =
      `Env_findQ (IndSpec_install SS env) rl.ctor =
       Env_findQ (IndSpec_envCtors SS env) rl.ctor` by
        metis_tac[install_stored_rule_lookup] >> gvs[] >>
      use_mCtors k
    val new_rule =
      qpat_x_assum `(IndSpec_recInfo SS).kind = _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [IndSpec_recInfo_def]) >> gvs[] >>
      drule IndSpec_mem_rules >>
      disch_then (qx_choose_then `jnew` (qx_choose_then `dnew` strip_assume_tac)) >> gvs[]
    val new_ctor =
      `Env_findQ (IndSpec_install SS env) dnew.name = SOME (IndSpec_ctorInfo SS dnew)` by
        metis_tac[install_new_ctor_lookup] >> gvs[]
  in
    rpt strip_tac >>
    `IndLib L /\ LevelOracle lo` by simp[] >>
    `EnvModel L (IndSpec_envCtors SS env) (IndSpec_M3 L SS M)` by
      metis_tac[IndSpec_mCtors] >>
    `ALL_DISTINCT (MAP (\d. d.name) SS.toIndBase.ctors)` by
      metis_tac[IndSpec_Ok_nodup_ctors] >>
    `Env_findQ env SS.toIndBase.recName = NONE` by
      (irule IndSpec_Ok_fresh >> simp[] >> metis_tac[]) >>
    rewrite_tac[EnvModel_def] >> rpt conj_tac
    >- (open_field >> split_lookup "c"
        >- metis_tac[IndSpec_type_ok_rec]
        >> use_mCtors 0)
    >- (open_field >> split_lookup "c"
        >- gvs[ConstInfo_valueQ_def, IndSpec_recInfo_def, ConstKind_valueQ_def]
        >> use_mCtors 1)
    >- (open_field >> split_lookup "c"
        >- (new_rule >> new_ctor >> apply_law IndSpec_rec_rule_law)
        >> stored_rule 2)
    >- (open_field >> split_lookup "c"
        >- (new_rule >> gvs[])
        >> stored_rule 3)
    >- (open_field >> split_lookup "II"
        >- gvs[IndSpec_recInfo_def]
        >> use_mCtors 4)
    >- (open_field >> split_lookup "c"
        >- (new_rule >> new_ctor >> apply_law IndSpec_rec_rule_slot)
        >> stored_rule 5)
    >- (open_field >> split_lookup "c"
        >- (new_rule >>
            drule IndSpec_isK_spec >>
            disch_then (qx_choose_then `dk` strip_assume_tac) >>
            `jnew = 0 /\ dnew = dk` by metis_tac[install_single_ctor_index] >>
            gvs[] >> apply_law IndSpec_rec_rule_lawK)
        >> use_mCtors 6)
  end
QED
