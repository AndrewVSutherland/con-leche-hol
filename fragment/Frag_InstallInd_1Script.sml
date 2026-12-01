Theory Frag_InstallInd_1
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

(* Lean: Fragment.IndSpec.Ok.fresh  InstallInd.lean:43 *)
Theorem IndSpec_Ok_fresh:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> !m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: MAP (\c. c.name) SS.toIndBase.ctors) ==> Env_findQ env m = NONE
Proof
  rw[IndSpec_Ok_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Ok.freshI  InstallInd.lean:47 *)
Theorem IndSpec_Ok_freshI:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> Env_findQ env SS.toIndBase.name = NONE
Proof
  metis_tac[IndSpec_Ok_fresh, MEM]
QED

(* Lean: Fragment.IndSpec.Ok.scoped  InstallInd.lean:49 *)
Theorem IndSpec_Ok_scoped:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> IndSpec_Scoped SS env
Proof
  rw[IndSpec_Ok_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Ok.nodup  InstallInd.lean:51 *)
Theorem IndSpec_Ok_nodup:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  rw[IndSpec_Ok_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Ok.nodup_ctors  InstallInd.lean:53 *)
Theorem IndSpec_Ok_nodup_ctors:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> ALL_DISTINCT (MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  rpt strip_tac >> drule_all IndSpec_Ok_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.Ok.name_not_mem  InstallInd.lean:55 *)
Theorem IndSpec_Ok_name_not_mem:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> ~MEM SS.toIndBase.name (SS.toIndBase.recName :: MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  rpt strip_tac >> drule_all IndSpec_Ok_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.Ok.rec_not_mem  InstallInd.lean:58 *)
Theorem IndSpec_Ok_rec_not_mem:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> ~MEM SS.toIndBase.recName (MAP (\c. c.name) SS.toIndBase.ctors)
Proof
  rpt strip_tac >> drule_all IndSpec_Ok_nodup >> simp[]
QED

(* Lean: Fragment.IndSpec.Ok.name_ne_rec  InstallInd.lean:61 *)
Theorem IndSpec_Ok_name_ne_rec:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> SS.toIndBase.name <> SS.toIndBase.recName
Proof
  rpt strip_tac >> drule_all IndSpec_Ok_name_not_mem >> simp[]
QED

(* Lean: Fragment.IndSpec.Ok.ctorOf?_name  InstallInd.lean:64 *)
Theorem IndSpec_Ok_ctorOfQ_name:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> IndSpec_ctorOfQ SS SS.toIndBase.name = NONE
Proof
  rpt strip_tac >> irule IndSpec_ctorOfQ_none >>
  drule_all IndSpec_Ok_name_not_mem >> simp[MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Ok.ctorOf?_rec  InstallInd.lean:69 *)
Theorem IndSpec_Ok_ctorOfQ_rec:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> IndSpec_ctorOfQ SS SS.toIndBase.recName = NONE
Proof
  rpt strip_tac >> irule IndSpec_ctorOfQ_none >>
  drule_all IndSpec_Ok_rec_not_mem >> simp[MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Ok.ctor_ne_rec  InstallInd.lean:74 *)
Theorem IndSpec_Ok_ctor_ne_rec:
  LevelOracle lo ==> IndSpec_Ok lo SS env ==> !j c. oEL j SS.toIndBase.ctors = SOME c ==> c.name <> SS.toIndBase.recName
Proof
  rpt strip_tac >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM] >>
  drule_all IndSpec_Ok_rec_not_mem >> simp[MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.agree_M₃  InstallInd.lean:78 *)
Theorem IndSpec_agree_M3:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> IndSpec_Ok lo SS env ==> !M. AgreeOn env M (IndSpec_M3 L SS M)
Proof
  rw[AgreeOn_def] >>
  `~MEM c (SS.toIndBase.name :: SS.toIndBase.recName :: MAP (\x. x.name) SS.toIndBase.ctors)`
    by metis_tac[IndSpec_Ok_fresh, IS_SOME_DEF] >>
  `IndSpec_ctorOfQ SS c = NONE` by
    (irule IndSpec_ctorOfQ_none >> fs[MEM_MAP] >> metis_tac[]) >>
  fs[IndSpec_M3_def, IndSpec_M2_def, IndSpec_M1_def, IndSpec_M1F_def]
QED

(* Lean: Fragment.IndSpec.noCont_of_plain  InstallInd.lean:94 *)
Theorem IndSpec_noCont_of_plain:
  SS.nest = NONE ==> IndSpec_Scoped SS env ==> IndSpec_NoCont SS
Proof
  rw[IndSpec_NoCont_def] >> Cases_on `f` >> simp[Field_isCont_def] >>
  `?i. oEL i c.fields = SOME Field_container` by metis_tac[MEM_EL, oEL_EQ_EL] >>
  RULE_ASSUM_TAC (REWRITE_RULE [IndSpec_Scoped_def]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  qpat_x_assum `!ct. MEM ct SS.toIndBase.ctors ==> _` (qspec_then `c` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `!j f. oEL j c.fields = SOME f ==> IndSpec_fieldScoped SS env _ f`
    (qspecl_then [`i`, `Field_container`] mp_tac) >>
  fs[IndSpec_fieldScoped_def]
QED

(* Lean: Fragment.IndSpec.Ok.noCont  InstallInd.lean:106 *)
Theorem IndSpec_Ok_noCont:
  LevelOracle lo ==> SS.nest = NONE ==> IndSpec_Ok lo SS env ==> IndSpec_NoCont SS
Proof
  metis_tac[IndSpec_noCont_of_plain, IndSpec_Ok_scoped]
QED
