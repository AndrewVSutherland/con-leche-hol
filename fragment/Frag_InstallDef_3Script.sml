Theory Frag_InstallDef_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1
  Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7 Frag_Sound_8
  Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13 Frag_Sound_14 Frag_Sound_15
  Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3 Frag_InstallDef_1 Frag_InstallDef_2

Theorem install_def_semantics[local]:
  !(L : 'V lib) lo env M ci v TT s u.
    SetLib L /\ LevelOracle lo /\ EnvModel L env M /\
    Infer lo env [] ci.type s /\ Red lo env [] s (Expr_sort u) /\
    Infer lo env [] v TT /\ DefEq lo env [] TT ci.type ==>
    !phi rho ls.
      WellDenoted L M phi rho (Expr_instL ci.lparams ls ci.type) /\
      SetLib_IsTy L (interp L M phi rho (Expr_instL ci.lparams ls ci.type)) /\
      WellDenoted L M phi rho (Expr_instL ci.lparams ls v) /\
      L.Mem (interp L M phi rho (Expr_instL ci.lparams ls v))
            (interp L M phi rho (Expr_instL ci.lparams ls ci.type))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[WellDenoted_instL,interp_instL] >>
  qabbrev_tac `psi = Level_substVal phi ci.lparams ls` >>
  `Sat L M psi [] rho` by simp[Sat_def] >>
  `InferSem L env M psi [] ci.type s` by metis_tac[infer_sound] >>
  `RedSem L env M psi [] s (Expr_sort u)` by metis_tac[red_sound] >>
  `WellDenoted L M psi rho ci.type /\
   L.Mem (interp L M psi rho ci.type) (SetLib_typeU L (Level_eval psi u))`
    by metis_tac[Infer_mem_typeU_of] >>
  `SetLib_IsTy L (interp L M psi rho ci.type)`
    by metis_tac[SetLib_IsTy_of_mem_typeU] >>
  `InferSem L env M psi [] v TT` by metis_tac[infer_sound] >>
  `DefEqSem L env M psi [] TT ci.type` by metis_tac[defeq_sound] >>
  qpat_x_assum `InferSem L env M psi [] v TT`
    (mp_tac o Q.SPEC `rho` o MP_CANON o REWRITE_RULE[InferSem_def]) >>
  impl_tac >- simp[] >> strip_tac >>
  `interp L M psi rho TT = interp L M psi rho ci.type`
    by metis_tac[DefEqSem_def,SetLib_IsTy_ne_pt] >>
  metis_tac[]
QED

Theorem install_def_extend[local]:
  !(L : 'V lib) env M c ci v.
    Env_Scoped env /\ EnvModel L env M /\ Env_findQ env c = NONE /\
    ci.kind = ConstKind_defn v /\
    (!phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
      WellDenoted L M phi rho (Expr_instL ci.lparams ls ci.type) /\
      SetLib_IsTy L (interp L M phi rho (Expr_instL ci.lparams ls ci.type)) /\
      L.Mem (M c (MAP (Level_eval phi) ls))
            (interp L M phi rho (Expr_instL ci.lparams ls ci.type)) /\
      WellDenoted L M phi rho (Expr_instL ci.lparams ls v) /\
      interp L M phi rho (Expr_instL ci.lparams ls v) = M c (MAP (Level_eval phi) ls)) ==>
    EnvModel L (Env_add env c ci) M
Proof
  rpt gen_tac >> strip_tac >>
  `!n cj nP nM nMin nI rules rl. Env_findQ env n = SOME cj /\
    cj.kind = ConstKind_recursor nP nM nMin nI rules /\ MEM rl rules ==>
    rl.ctor <> c`
    by (rpt gen_tac >> strip_tac >>
        qpat_x_assum `Env_Scoped env`
          (mp_tac o CONJUNCT2 o UNDISCH o Q.SPEC `rl` o UNDISCH o
           Q.SPECL [`nP`,`nM`,`nMin`,`nI`,`rules`] o CONJUNCT2 o CONJUNCT2 o
           UNDISCH o Q.SPECL [`n`,`cj`] o REWRITE_RULE[Env_Scoped_def]) >>
        metis_tac[Env_ne_of_isSome_findQ]) >>
  qpat_x_assum `EnvModel L env M` (strip_assume_tac o REWRITE_RULE[EnvModel_def]) >>
  simp[EnvModel_def,Env_findQ_add] >>
  rpt conj_tac >> rpt gen_tac >> IF_CASES_TAC >>
  rpt (gen_tac ORELSE disch_tac) >> gvs[ConstInfo_valueQ_def,ConstKind_valueQ_def] >>
  TRY (qpat_x_assum `(if rl.ctor = c then SOME ci else Env_findQ env rl.ctor) = SOME cij`
    (fn h =>
      `rl.ctor <> c` by
        (qpat_x_assum `!n cj nP nM nMin nI rules rl. _`
          (qspecl_then [`c'`,`ci'`,`numParams`,`numMotives`,`numMinors`,`numIndices`,`rules`,`rl`] mp_tac) >>
         simp[]) >>
      mp_tac h >> simp[] >> strip_tac)) >>
  rpt conj_tac >>
  first_assum (fn th => drule_all th >> simp[] >> NO_TAC)
QED

(* Lean: Fragment.install_def  InstallDef.lean:351 *)
Theorem install_def:
  !(L : 'V lib) lo env c ci. IndLib L /\ LevelOracle lo ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> DefOk lo env c ci ==>
      ?M'. EnvModel L (Env_add env c ci) M' /\
        (!n. IS_SOME (Env_findQ env n) ==> !ls. M' n ls = M n ls) /\
        (!v. ci.kind = ConstKind_defn v ==> !ls. M' c ls = defVal L M ci v ls)
Proof
  rpt strip_tac >>
  qpat_assum `DefOk lo env c ci` (strip_assume_tac o REWRITE_RULE[DefOk_def]) >>
  `Expr_Scoped env ci.lparams 0 v` by metis_tac[DefOk_value_scoped] >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  qabbrev_tac `N = \n ls. if n = c then defVal L M ci v ls else M n ls` >>
  `!n. IS_SOME (Env_findQ env n) ==> !ls. M n ls = N n ls`
    by (rpt strip_tac >> `n <> c` by metis_tac[Env_ne_of_isSome_findQ] >>
        simp[Abbr`N`]) >>
  `!ls. N c ls = defVal L M ci v ls` by simp[Abbr`N`] >>
  `EnvModel L env N` by metis_tac[EnvModel_transport] >>
  `!phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
    N c (MAP (Level_eval phi) ls) = interp L N phi rho (Expr_instL ci.lparams ls v)`
    by (asm_rewrite_tac[] >> metis_tac[defVal_eq]) >>
  `!phi rho ls.
    WellDenoted L N phi rho (Expr_instL ci.lparams ls ci.type) /\
    SetLib_IsTy L (interp L N phi rho (Expr_instL ci.lparams ls ci.type)) /\
    WellDenoted L N phi rho (Expr_instL ci.lparams ls v) /\
    L.Mem (interp L N phi rho (Expr_instL ci.lparams ls v))
          (interp L N phi rho (Expr_instL ci.lparams ls ci.type))`
    by (qspecl_then [`L`,`lo`,`env`,`N`,`ci`,`v`,`TT`,`s`,`u`]
          match_mp_tac install_def_semantics >> simp[]) >>
  qexists_tac `N` >> conj_tac >-
    (qspecl_then [`L`,`env`,`N`,`c`,`ci`,`v`] match_mp_tac install_def_extend >> simp[] >>
     rpt strip_tac >> metis_tac[]) >>
  fs[] >> metis_tac[]
QED
