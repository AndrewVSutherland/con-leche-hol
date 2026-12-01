Theory Frag_InstallInd_2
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
  Frag_InstallInd_1

(* Lean: Fragment.IndSpec.reader₃  InstallInd.lean:109 *)
Theorem IndSpec_reader3:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Ok lo SS env ==> !M phi. IndSpec_Reader2 L env SS M phi (IndSpec_M3 L SS M) phi
Proof
  rpt strip_tac >>
  `AgreeOn env M (IndSpec_M3 L SS M)` by metis_tac[IndSpec_agree_M3] >>
  `SS.toIndBase.name <> SS.toIndBase.recName` by metis_tac[IndSpec_Ok_name_ne_rec] >>
  `IndSpec_ctorOfQ SS SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_ctorOfQ_name] >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by metis_tac[IndSpec_Ok_nodup_ctors] >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_Ok_scoped, IndSpec_Scoped_def, IndSpec_NoRecDep_def] >>
  simp[IndSpec_Reader2_def, IndSpec_Reader_def] >> conj_tac
  >- (simp[IndSpec_M3_def, IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def] >>
      rpt strip_tac >> irule IndSpec_adm_Fam_of >>
      metis_tac[IndSpec_contOk_of_plain]) >>
  rpt strip_tac >>
  `c.name <> SS.toIndBase.recName` by metis_tac[IndSpec_Ok_ctor_ne_rec] >>
  `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >>
  simp[IndSpec_M3_def, IndSpec_M2_def]
QED

(* Lean: Fragment.IndSpec.reader₂  InstallInd.lean:122 *)
Theorem IndSpec_reader2:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Ok lo SS env ==> !M phi phi'. (!n. MEM n SS.toIndBase.lparams ==> phi' n = phi n) ==>
  IndSpec_Reader2 L env SS M phi (IndSpec_M2 L SS M) phi'
Proof
  rpt strip_tac >>
  `AgreeOn env M (IndSpec_M3 L SS M)` by metis_tac[IndSpec_agree_M3] >>
  `Env_findQ env SS.toIndBase.recName = NONE` by
    (irule IndSpec_Ok_fresh >> simp[] >> metis_tac[]) >>
  `AgreeOn env M (IndSpec_M2 L SS M)` by
    (rw[AgreeOn_def] >>
     rename1 `IS_SOME (Env_findQ env n)` >>
     rename1 `M n levels = _` >>
     `M n levels = IndSpec_M3 L SS M n levels` by metis_tac[AgreeOn_def] >>
     Cases_on `n = SS.toIndBase.recName` >>
     gvs[IndSpec_M3_def] >> metis_tac[]) >>
  `IndSpec_ctorOfQ SS SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_ctorOfQ_name] >>
  `ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)` by metis_tac[IndSpec_Ok_nodup_ctors] >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_Ok_scoped, IndSpec_Scoped_def, IndSpec_NoRecDep_def] >>
  simp[IndSpec_Reader2_def, IndSpec_Reader_def] >>
  conj_tac
  >- (simp[IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def] >> rpt strip_tac >> irule IndSpec_adm_Fam_of >> metis_tac[IndSpec_contOk_of_plain]) >>
  rpt strip_tac >>
  `IndSpec_ctorOfQ SS c.name = SOME (j,c)` by metis_tac[IndSpec_ctorOfQ_of_getElemQ] >> simp[IndSpec_M2_def]
QED

(* Lean: Fragment.IndSpec.lparams_map_substVal  InstallInd.lean:142 *)
Theorem IndSpec_lparams_map_substVal:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> !phi ls. LENGTH ls = LENGTH SS.toIndBase.lparams ==>
  MAP (Level_substVal phi SS.toIndBase.lparams ls) SS.toIndBase.lparams = MAP (Level_eval phi) ls
Proof
  rpt strip_tac >> irule map_substVal_eq >>
  metis_tac[IndSpec_Ok_scoped, IndSpec_Scoped_def]
QED

(* Lean: Fragment.IndSpec.indFib_of_readers  InstallInd.lean:150 *)
Theorem IndSpec_indFib_of_readers:
  IndLib (L : 'V lib) ==> IndSpec_Scoped SS env ==> (!phi. IndSpec_Reader L SS env M phi FF M' phi) ==>
  (!phi ps iss. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
     FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss ==>
     L.Mem (FF (MAP phi SS.toIndBase.lparams) ps iss) (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))) ==>
  IndFibLaw L M' SS.toIndBase.name (IndSpec_indInfo SS) (IndSpec_nP SS) (IndSpec_nI SS) SS
Proof
  simp[IndFibLaw_def, IndSpec_indInfo_def] >> rpt strip_tac >>
  qabbrev_tac `psi = Level_substVal phi SS.toIndBase.lparams ls` >>
  `MAP psi SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
    (unabbrev_all_tac >> irule map_substVal_eq >> metis_tac[IndSpec_Scoped_def]) >>
  `TeleFitV L M' psi rho (IndSpec_indType SS) vs` by
    (qpat_x_assum `TeleFitV _ _ _ _ _ _` mp_tac >> simp[Abbr`psi`, TeleFitV_instL]) >>
  `IndSpec_Reader L SS env M psi FF M' psi` by metis_tac[] >>
  `IndSpec_u0 SS (MAP psi SS.toIndBase.lparams) = Level_eval psi SS.toIndBase.sort` by
    metis_tac[IndSpec_Reader_u0_eq, IndSpec_Scoped_def] >>
  `IndSpec_z SS (MAP psi SS.toIndBase.lparams) =
   (Level_eval phi (Level_subst SS.toIndBase.lparams ls SS.toIndBase.sort) = 0)` by
    (simp[IndSpec_z_def, Level_eval_subst] >> fs[Abbr`psi`]) >>
  `M' SS.toIndBase.name (MAP (Level_eval phi) ls) =
    IndSpec_famSetF L SS M (MAP psi SS.toIndBase.lparams) FF` by
    metis_tac[IndSpec_Reader_def] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `IndSpec_z SS _ = _` (SUBST1_TAC o SYM) >>
  irule IndSpec_Reader_fib_app >>
  metis_tac[ADD_COMM]
QED

(* Lean: Fragment.IndSpec.agree_M₁F  InstallInd.lean:199 *)
Theorem IndSpec_agree_M1F:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_Ok lo SS env ==> !M FF. AgreeOn env M (IndSpec_M1F L SS M FF)
Proof
  simp[AgreeOn_def, IndSpec_M1F_def] >> rpt strip_tac >>
  Cases_on `c = SS.toIndBase.name` >> fs[] >> metis_tac[IndSpec_Ok_freshI, IS_SOME_DEF]
QED

(* Lean: Fragment.IndSpec.readerF  InstallInd.lean:208 *)
Theorem IndSpec_readerF:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_Ok lo SS env ==> !M FF. (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==> !phi. IndSpec_Reader L SS env M phi FF (IndSpec_M1F L SS M FF) phi
Proof
  rpt strip_tac >> simp[IndSpec_Reader_def] >>
  `AgreeOn env M (IndSpec_M1F L SS M FF)` by metis_tac[IndSpec_agree_M1F] >>
  simp[IndSpec_M1F_def]
QED

(* Lean: Fragment.IndSpec.IsTy_indType  InstallInd.lean:218 *)
Theorem IndSpec_IsTy_indType:
  IndLib (L : 'V lib) ==> SetLib_IsTy L (interp L M' phi rho (IndSpec_indType SS))
Proof
  strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[IndSpec_indType_def] >> irule IsTy_interp_mkPis >>
  simp[interp_sort, SetLib_IsTy_typeU]
QED

(* Lean: Fragment.IndSpec.type_ok_indF  InstallInd.lean:225 *)
Theorem IndSpec_type_ok_indF:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==> (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
  WellDenoted L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
  SetLib_IsTy L (interp L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
  L.Mem (IndSpec_M1F L SS M FF SS.toIndBase.name (MAP (Level_eval phi) ls)) (interp L (IndSpec_M1F L SS M FF) phi rho (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))
Proof
  simp[IndSpec_indInfo_def] >> strip_tac >> rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qabbrev_tac `MX = IndSpec_M1F L SS M FF` >>
  qabbrev_tac `psi = Level_substVal phi SS.toIndBase.lparams ls` >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `AgreeOn env M MX` by (unabbrev_all_tac >> metis_tac[IndSpec_agree_M1F]) >>
  `EnvModel L env MX` by metis_tac[EnvModel_transport, AgreeOn_def] >>
  `?TT. Infer lo env [] (IndSpec_indType SS) TT` by metis_tac[IndSpec_Ok_def] >>
  `InferSem L env MX psi [] (IndSpec_indType SS) TT` by metis_tac[infer_sound] >>
  `WellDenoted L MX psi rho (IndSpec_indType SS)` by fs[InferSem_def, Sat_def] >>
  `IndSpec_Reader L SS env M psi FF MX psi` by
    (unabbrev_all_tac >> metis_tac[IndSpec_readerF]) >>
  `MAP psi SS.toIndBase.lparams = MAP (Level_eval phi) ls` by
    (unabbrev_all_tac >> metis_tac[IndSpec_lparams_map_substVal]) >>

  `MX SS.toIndBase.name (MAP (Level_eval phi) ls) =
    IndSpec_famSetF L SS M (MAP psi SS.toIndBase.lparams) FF` by metis_tac[IndSpec_Reader_def] >>
  `L.Mem (IndSpec_famSetF L SS M (MAP psi SS.toIndBase.lparams) FF)
    (interp L MX psi rho (IndSpec_indType SS))` by
    (irule IndSpec_Reader_famSet_mem >> metis_tac[]) >>
  simp[WellDenoted_instL, interp_instL] >>
  unabbrev_all_tac >> fs[IndSpec_IsTy_indType] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.mIndF  InstallInd.lean:243 *)
Theorem IndSpec_mIndF:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==> (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  EnvModel L (IndSpec_envInd SS env) (IndSpec_M1F L SS M FF)
Proof
  rpt strip_tac >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `EnvModel L env (IndSpec_M1F L SS M FF)` by
    metis_tac[EnvModel_transport, IndSpec_agree_M1F, AgreeOn_def] >>
  `!c ci nP nM nMin nI rules rl. Env_findQ env c = SOME ci ==>
    ci.kind = ConstKind_recursor nP nM nMin nI rules ==> MEM rl rules ==>
    rl.ctor <> SS.toIndBase.name` by metis_tac[Env_Scoped_def, IS_SOME_DEF] >>
  `!phi rho ls. LENGTH ls = LENGTH (IndSpec_indInfo SS).lparams ==>
    WellDenoted L (IndSpec_M1F L SS M FF) phi rho
      (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type) /\
    SetLib_IsTy L (interp L (IndSpec_M1F L SS M FF) phi rho
      (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type)) /\
    L.Mem (IndSpec_M1F L SS M FF SS.toIndBase.name (MAP (Level_eval phi) ls))
      (interp L (IndSpec_M1F L SS M FF) phi rho
        (Expr_instL (IndSpec_indInfo SS).lparams ls (IndSpec_indInfo SS).type))` by
    metis_tac[IndSpec_type_ok_indF] >>
  `IndFibLaw L (IndSpec_M1F L SS M FF) SS.toIndBase.name (IndSpec_indInfo SS)
    (IndSpec_nP SS) (IndSpec_nI SS) SS` by
    (irule IndSpec_indFib_of_readers >> metis_tac[IndSpec_Ok_scoped, IndSpec_readerF]) >>
  `ConstInfo_valueQ (IndSpec_indInfo SS) = NONE` by
    simp[ConstInfo_valueQ_def, ConstKind_valueQ_def, IndSpec_indInfo_def] >>
  `(IndSpec_indInfo SS).kind = ConstKind_induct (IndSpec_nP SS) (IndSpec_nI SS)
    (MAP (\x. x.name) SS.toIndBase.ctors) SS` by simp[IndSpec_indInfo_def] >>
  qpat_x_assum `EnvModel L env (IndSpec_M1F L SS M FF)`
    (strip_assume_tac o PURE_REWRITE_RULE [EnvModel_def]) >>
  PURE_REWRITE_TAC [EnvModel_def, IndSpec_envInd_findQ] >>
  rpt conj_tac >> rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.mIndF_M  InstallInd.lean:321 *)
Theorem IndSpec_mIndF_M:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> Env_Scoped env ==> EnvModel L env M ==>
  IndSpec_Ok lo SS env ==>
  !FF. (!ls' ps iss. L.Mem (FF ls' ps iss) (SetLib_typeU L (IndSpec_u0 SS ls'))) ==> (!ls' ps iss. IndSpec_adm L SS ls' (FF ls' ps iss) = FF ls' ps iss) ==>
  IndSpec_M1F L SS M FF = IndSpec_M1F L SS M FF
Proof
  simp[]
QED

(* Lean: Fragment.IndSpec.wd_ctorType_of  InstallInd.lean:326 *)
Theorem IndSpec_wd_ctorType_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_Ok lo SS env ==> EnvModel L (IndSpec_envInd SS env) MX ==> !c. MEM c SS.toIndBase.ctors ==>
  !phi rho. WellDenoted L MX phi rho (IndSpec_ctorType SS c)
Proof
  rpt strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `?TT u. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT /\
          Red lo (IndSpec_envInd SS env) [] TT (Expr_sort u)` by metis_tac[IndSpec_Ok_def] >>
  `InferSem L (IndSpec_envInd SS env) MX phi [] (IndSpec_ctorType SS c) TT` by
    metis_tac[infer_sound] >>
  fs[InferSem_def, Sat_def]
QED

(* Lean: Fragment.IndSpec.ty_ctorType_of  InstallInd.lean:334 *)
Theorem IndSpec_ty_ctorType_of:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_Ok lo SS env ==> EnvModel L (IndSpec_envInd SS env) MX ==> !c. MEM c SS.toIndBase.ctors ==>
  !phi rho. SetLib_IsTy L (interp L MX phi rho (IndSpec_ctorType SS c))
Proof
  rpt strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `?TT u. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT /\
          Red lo (IndSpec_envInd SS env) [] TT (Expr_sort u)` by metis_tac[IndSpec_Ok_def] >>
  `InferSem L (IndSpec_envInd SS env) MX phi [] (IndSpec_ctorType SS c) TT` by
    metis_tac[infer_sound] >>
  `RedSem L (IndSpec_envInd SS env) MX phi [] TT (Expr_sort u)` by metis_tac[red_sound] >>
  `Sat L MX phi [] rho` by simp[Sat_def] >>
  `L.Mem (interp L MX phi rho (IndSpec_ctorType SS c)) (SetLib_typeU L (Level_eval phi u))` by
    metis_tac[Infer_mem_typeU_of] >>
  metis_tac[SetLib_IsTy_of_mem_typeU]
QED

(* Lean: Fragment.IndSpec.fieldCtx_drop  InstallInd.lean:344 *)
Theorem IndSpec_fieldCtx_drop:
  DROP n (IndSpec_fieldCtx SS fields) = IndSpec_fieldCtx SS (DROP n fields)
Proof
  qid_spec_tac `fields` >> Induct_on `n` >> simp[] >>
  Cases >> simp[IndSpec_fieldCtx_def]
QED

(* Lean: Fragment.IndSpec.FitsVals_drop  InstallInd.lean:351 *)
Theorem IndSpec_FitsVals_drop:
  IndLib (L : 'V lib) ==> !n. FitsVals L M' phi rho Gamma vs ==> FitsVals L M' phi rho (DROP n Gamma) (DROP n vs)
Proof
  strip_tac >> qid_spec_tac `vs` >> qid_spec_tac `Gamma` >>
  Induct_on `n` >> simp[] >> Cases >> Cases >> simp[FitsVals_def]
QED

(* Lean: Fragment.IndSpec.CtxWD_append_of  InstallInd.lean:373 *)
Theorem IndSpec_CtxWD_append_of:
  IndLib (L : 'V lib) ==> CtxWD L M' phi rho Delta ==> !Gamma.
  (!ws. FitsVals L M' phi rho Delta ws ==> CtxWD L M' phi (consList ws rho) Gamma) ==>
  CtxWD L M' phi rho (Gamma ++ Delta)
Proof
  rpt strip_tac >> `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qpat_x_assum `!ws. _` mp_tac >>
  Induct_on `Gamma` >> simp[CtxWD_def] >> rpt (gen_tac ORELSE disch_tac) >>
  `LENGTH vs = LENGTH (Gamma ++ Delta)` by metis_tac[FitsVals_length] >>
  qabbrev_tac `vs1 = TAKE (LENGTH Gamma) vs` >>
  qabbrev_tac `ws = DROP (LENGTH Gamma) vs` >>
  `LENGTH vs1 = LENGTH Gamma` by (simp[Abbr`vs1`] >> irule LENGTH_TAKE >> simp[]) >>
  `vs = vs1 ++ ws` by simp[Abbr`vs1`, Abbr`ws`, TAKE_DROP] >>
  `FitsVals L M' phi rho Delta ws /\ FitsVals L M' phi (consList ws rho) Gamma vs1` by
    metis_tac[FitsVals_append] >>
  simp[consList_append] >> metis_tac[]
QED
