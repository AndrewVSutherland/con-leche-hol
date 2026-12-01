Theory Frag_IndSem_7
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6

(* Lean: Fragment.IndSpec.famOp_mono  IndSem.lean:1417 *)
Theorem IndSpec_famOp_mono:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_ContOk L SS M ls ps ==> MonoFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps)
Proof
  rpt strip_tac >> irule AccFam_mono >>
  metis_tac[IndSpec_famOp_acc]
QED

(* Lean: Fragment.IndSpec.FitsFields_mono  IndSem.lean:1424 *)
Theorem IndSpec_FitsFields_mono:
  IndLib L ==> IndSpec_ContOk L SS M ls ps ==> !WW WW'. InUniv L (IndSpec_u0 SS ls) WW ==> InUniv L (IndSpec_u0 SS ls) WW' ==> FamLe L WW WW' ==>
    !fields fs. IndSpec_FitsFields L SS M ls WW ps fields fs ==> IndSpec_FitsFields L SS M ls WW' ps fields fs
Proof
  rpt strip_tac >>
  qpat_assum `IndLib L` (fn il =>
    qpat_assum `IndSpec_ContOk L SS M ls ps` (fn co =>
      mp_tac (MATCH_MP (MATCH_MP IndSpec_FitsFields_retype il) co))) >>
  disch_then (qspecl_then [`WW`,`WW'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fields`,`fs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then irule >> conj_tac >> rpt strip_tac
  >- (sg `L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L SS M ls WW ps (IndSpec_earlier fs k) (Field_reflexive tele es))`
      >- (qpat_assum `IndLib L` (fn il =>
            qpat_assum `IndSpec_FitsFields _ _ _ _ _ _ _ _` (fn fit =>
              qspecl_then [`k`,`Field_reflexive tele es`] mp_tac
                (MATCH_MP (MATCH_MP IndSpec_FitsFields_get il) fit))) >> simp[]) >>
      sg `L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
            (IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es)))`
      >- (qpat_x_assum `L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ _)` mp_tac >>
          simp[IndSpec_fieldSet_def] >>
          strip_tac >>
          sg `SetLib L` >- fs[IndLib_def,UnivLib_def] >>
          drule_then (qspecl_then [`M`,`IndSpec_psi SS ls`,
            `consList (IndSpec_earlier fs k) (envP L ps)`,`tele`,
            `\rho'. IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls rho' es))`,
            `IndSpec_fieldVal L fs k`,`ys`] mp_tac) appList_mem_of_piCtx >> simp[]) >>
      fs[FamLe_def,SetLib_Sub_def] >>
      metis_tac[REWRITE_RULE [SetLib_Sub_def] IndSpec_reflBody_sub])
  >- (sg `L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L SS M ls WW ps (IndSpec_earlier fs k) Field_container)`
      >- (qpat_assum `IndLib L` (fn il =>
            qpat_assum `IndSpec_FitsFields _ _ _ _ _ _ _ _` (fn fit =>
              qspecl_then [`k`,`Field_container`] mp_tac
                (MATCH_MP (MATCH_MP IndSpec_FitsFields_get il) fit))) >> simp[]) >>
      sg `IndSpec_ContClause L SS M ls N ps`
      >- fs[IndSpec_ContOk_def] >>
      sg `L.Mem (IndSpec_fieldVal L fs k) (IndSpec_classSet L SS M ls N ps (WW (IndSpec_memberIdx L SS M ls N ps)))`
      >- metis_tac[IndSpec_fieldSet_container] >>
      fs[InUniv_def,FamLe_def] >>
      qpat_assum `IndLib L` (fn il =>
        qpat_assum `IndSpec_ContClause L SS M ls N ps` (fn co =>
          qspecl_then [`WW (IndSpec_memberIdx L SS M ls N ps)`,
            `WW' (IndSpec_memberIdx L SS M ls N ps)`] mp_tac
            (MATCH_MP (MATCH_MP IndSpec_ContClause_mono il) co))) >>
      simp[SetLib_Sub_def])
QED

(* Lean: Fragment.IndSpec.closedFam  IndSem.lean:1443 *)
Theorem IndSpec_closedFam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> ?X. IsClosedFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) X
Proof
  rpt strip_tac >>
  sg `UnivLib L` >- fs[IndLib_def] >>
  sg `MapsFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps)`
  >- metis_tac[IndSpec_famOp_maps] >>
  Cases_on `IndSpec_z SS ls`
  >- (sg `IndSpec_u0 SS ls = 0` >- metis_tac[IndSpec_z_iff] >>
      fs[] >> metis_tac[closedFam_zero]) >>
  sg `IndSpec_u0 SS ls <> 0` >- metis_tac[IndSpec_u0_ne_zero] >>
  sg `L.Mem (IndSpec_bound L SS M ls ps) (L.univv (IndSpec_u0 SS ls))`
  >- metis_tac[IndSpec_bound_mem_univ] >>
  sg `AccFam L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) (IndSpec_bound L SS M ls ps)`
  >- metis_tac[IndSpec_famOp_acc] >>
  metis_tac[AccIter_closed_of_acc]
QED

(* Lean: Fragment.IndSpec.Fam  IndSem.lean:1458 *)
Definition IndSpec_Fam_def:
  IndSpec_Fam L SS M ls ps iss = lfpFamSet L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps) iss
End

(* Lean: Fragment.IndSpec.Fam_mem_univ  IndSem.lean:1463 *)
Theorem IndSpec_Fam_mem_univ:
  IndLib L ==> L.Mem (IndSpec_Fam L SS M ls ps iss) (L.univv (IndSpec_u0 SS ls))
Proof
  rw[IndSpec_Fam_def] >>
  sg `UnivLib L` >- fs[IndLib_def] >>
  metis_tac[REWRITE_RULE [InUniv_def] lfpFamSet_mem]
QED

(* Lean: Fragment.IndSpec.Fam_inUniv  IndSem.lean:1469 *)
Theorem IndSpec_Fam_inUniv:
  IndLib L ==> InUniv L (IndSpec_u0 SS ls) (IndSpec_Fam L SS M ls ps)
Proof
  simp[InUniv_def,IndSpec_Fam_mem_univ]
QED

(* Lean: Fragment.IndSpec.famOp_Fam  IndSem.lean:1471 *)
Theorem IndSpec_famOp_Fam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !iss. IndSpec_famOp L SS M ls ps (IndSpec_Fam L SS M ls ps) iss = IndSpec_Fam L SS M ls ps iss
Proof
  rpt strip_tac >>
  sg `IndSpec_Fam L SS M ls ps = lfpFamSet L (IndSpec_u0 SS ls) (IndSpec_famOp L SS M ls ps)`
  >- simp[FUN_EQ_THM,IndSpec_Fam_def] >>
  pop_assum SUBST1_TAC >>
  irule lfpFamSet_eq >>
  metis_tac[IndLib_def,IndSpec_closedFam,IndSpec_famOp_mono,IndSpec_famOp_maps]
QED

(* Lean: Fragment.IndSpec.mem_Fam  IndSem.lean:1478 *)
Theorem IndSpec_mem_Fam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !iss t. (L.Mem t (IndSpec_Fam L SS M ls ps iss) <=> IndSpec_Inst L SS M ls (IndSpec_Fam L SS M ls ps) ps iss t)
Proof
  rpt strip_tac >>
  sg `IndSpec_famOp L SS M ls ps (IndSpec_Fam L SS M ls ps) iss = IndSpec_Fam L SS M ls ps iss`
  >- metis_tac[IndSpec_famOp_Fam] >>
  metis_tac[IndSpec_mem_famOp]
QED

(* Lean: Fragment.IndSpec.ctorVal_mem_Fam  IndSem.lean:1487 *)
Theorem IndSpec_ctorVal_mem_Fam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !j c. oEL j SS.toIndBase.ctors = SOME c ==>
    !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==> L.Mem (IndSpec_ctorVal L SS ls j fs) (IndSpec_Fam L SS M ls ps (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx))
Proof
  rw[IndSpec_mem_Fam,IndSpec_Inst_def] >>
  qexistsl_tac [`j`,`c`,`fs`] >> simp[]
QED

(* Lean: Fragment.IndSpec.Fam_induction  IndSem.lean:1497 *)
Theorem IndSpec_Fam_induction:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !P.
    (!iss x. IndSpec_Inst L SS M ls (\iss'. L.sep (IndSpec_Fam L SS M ls ps iss') (P iss')) ps iss x ==> P iss x) ==>
    !iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==> P iss x
Proof
  ntac 4 disch_tac >> gen_tac >> disch_tac >>
  Q.ISPECL_THEN [`L`,`IndSpec_u0 SS ls`,`IndSpec_famOp L SS M ls ps`]
    mp_tac lfpFamSet_induction >>
  impl_tac >- fs[IndLib_def] >>
  impl_tac >- metis_tac[IndSpec_closedFam] >>
  impl_tac >- metis_tac[IndSpec_famOp_mono] >>
  disch_then (qspec_then `P` mp_tac) >>
  simp[sepFam_def,GSYM IndSpec_Fam_def,IndSpec_mem_famOp]
QED

(* Lean: Fragment.IndSpec.sepFam_inUniv  IndSem.lean:1508 *)
Theorem IndSpec_sepFam_inUniv:
  IndLib L ==> InUniv L (IndSpec_u0 SS ls) (\iss'. L.sep (IndSpec_Fam L SS M ls ps iss') (P iss'))
Proof
  rw[InUniv_def] >>
  sg `SetLib L` >- fs[IndLib_def,UnivLib_def] >>
  qpat_assum `SetLib L` (strip_assume_tac o REWRITE_RULE [SetLib_def]) >>
  qpat_assum `!n A P. L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)` irule >>
  irule IndSpec_Fam_mem_univ >> first_assum ACCEPT_TAC
QED

(* Lean: Fragment.IndSpec.FitsFields_of_sep  IndSem.lean:1513 *)
Theorem IndSpec_FitsFields_of_sep:
  IndLib L ==> IndSpec_ContOk L SS M ls ps ==> !P fields fs.
    IndSpec_FitsFields L SS M ls (\iss'. L.sep (IndSpec_Fam L SS M ls ps iss') (P iss')) ps fields fs ==> IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps fields fs
Proof
  rpt strip_tac >>
  sg `SetLib L` >- fs[IndLib_def,UnivLib_def] >>
  sg `FamLe L (\iss'. L.sep (IndSpec_Fam L SS M ls ps iss') (P iss')) (IndSpec_Fam L SS M ls ps)`
  >- simp[FamLe_def,SetLib_sep_sub] >>
  qpat_assum `IndLib L` (fn il =>
    qpat_assum `IndSpec_ContOk L SS M ls ps` (fn co =>
      qspecl_then [`\iss'. L.sep (IndSpec_Fam L SS M ls ps iss') (P iss')`,
        `IndSpec_Fam L SS M ls ps`] mp_tac
        (MATCH_MP (MATCH_MP IndSpec_FitsFields_mono il) co))) >>
  simp[IndSpec_sepFam_inUniv,IndSpec_Fam_inUniv] >>
  disch_then (qspecl_then [`fields`,`fs`] mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.Mem  IndSem.lean:1530 *)
Definition IndSpec_Mem_def:
  IndSpec_Mem L SS M ls ps iss x <=>
    ?j c fs. oEL j SS.toIndBase.ctors = SOME c /\ IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs /\
      iss = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx /\ x = L.tag (IndSpec_tagOf SS j) (L.tuple (REVERSE fs))
End

(* Lean: Fragment.IndSpec.mem_Fam_false  IndSem.lean:1553 *)
Theorem IndSpec_mem_Fam_false:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> ~(IndSpec_z SS ls) ==>
    !iss t. (L.Mem t (IndSpec_Fam L SS M ls ps iss) <=> IndSpec_Mem L SS M ls ps iss t)
Proof
  rw[IndSpec_mem_Fam,IndSpec_Mem_def,IndSpec_Inst_def,IndSpec_ctorVal_def]
QED

(* Lean: Fragment.IndSpec.Fam_mem_typeU  IndSem.lean:1561 *)
Theorem IndSpec_Fam_mem_typeU:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !iss. L.Mem (IndSpec_Fam L SS M ls ps iss) (SetLib_typeU L (IndSpec_u0 SS ls))
Proof
  rpt strip_tac >>
  sg `SetLib L` >- fs[IndLib_def,UnivLib_def] >>
  sg `L.Mem (IndSpec_Fam L SS M ls ps iss) (L.univv (IndSpec_u0 SS ls))`
  >- metis_tac[IndSpec_Fam_mem_univ] >>
  Cases_on `IndSpec_z SS ls`
  >- (sg `IndSpec_u0 SS ls = 0` >- metis_tac[IndSpec_z_iff] >>
      fs[SetLib_mem_typeU_zero]) >>
  sg `IndSpec_u0 SS ls <> 0` >- metis_tac[IndSpec_u0_ne_zero] >>
  simp[SetLib_mem_typeU_pos,SetLib_IsTy_def,SetLib_Strict_def] >>
  DISJ2_TAC >>
  sg `!x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==> ?i y. x = L.tag i y`
  >- (rw[IndSpec_mem_Fam_false,IndSpec_Mem_def] >> metis_tac[]) >>
  fs[IndLib_def] >> metis_tac[SetLib_exists_mem_pt]
QED

(* Lean: Fragment.IndSpec.adm_Fam  IndSem.lean:1585 *)
Theorem IndSpec_adm_Fam:
  IndLib L ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !iss. IndSpec_adm L SS ls (IndSpec_Fam L SS M ls ps iss) = IndSpec_Fam L SS M ls ps iss
Proof
  rpt strip_tac >> Cases_on `IndSpec_z SS ls` >- simp[IndSpec_adm_def] >>
  irule IndSpec_adm_eq_self >> simp[] >>
  rw[IndSpec_mem_Fam_false,IndSpec_Mem_def] >> fs[IndLib_def]
QED
