Theory Frag_NestClass_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2
  Frag_NestSem_3 Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1

(* Lean: Fragment.IndSpec.ClassFits_iff  NestClass.lean:328 *)
Theorem IndSpec_ClassFits_iff:
  IndLib L ==> !SS M ls N env.
    IndSpec_NestFacts L SS M ls N ==>
    LENGTH N.args + 1 = NestInfo_nPK N ==>
    LENGTH N.lsK = LENGTH N.K.lparams ==>
    IndSpec_Scoped (NestInfo_KS N) env ==>
    !c. MEM c N.K.ctors ==> !X Q ps.
    FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
    L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    !WW. (!y. L.Mem y (WW []) <=>
      L.Mem y (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
        (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) []) /\ Q y) ==>
    !fields n. DROP n c.fields = fields ==> !fs.
    (IndSpec_ClassFits L SS M ls N X Q ps (IndSpec_classFields SS N fields) fs <=>
     IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
       (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) fields fs)
Proof
  strip_tac >> rpt gen_tac >> ntac 8 (disch_tac >> rpt gen_tac) >>
  qid_spec_tac `n` >> Induct_on `fields` >> rpt (gen_tac ORELSE disch_tac) >> Cases_on `fs` >>
  simp[IndSpec_classFields_def, IndSpec_ClassFits_def, IndSpec_FitsFields_def] >>
  rename1 `DROP n c.fields = f::rest` >>
  rename1 `IndSpec_classFieldSet L SS M ls N X Q ps vs` >>
  `DROP (SUC n) c.fields = rest` by
    (qpat_x_assum `DROP n c.fields = f::rest` (mp_tac o AP_TERM (Term `DROP 1 : Field list -> Field list`)) >>
     simp[DROP_DROP_T, DROP_def, ADD1]) >>
  first_x_assum (qspec_then `SUC n` mp_tac) >>
  simp[] >> disch_then (qspec_then `vs` SUBST1_TAC) >>
  Cases_on `IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
    (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) rest vs` >> simp[] >>
  `LENGTH vs = LENGTH rest` by metis_tac[IndSpec_FitsFields_length] >>
  drule_then (qspecl_then [`SS`,`M`,`ls`,`N`,`env`,`c`,`f::rest`,`n`,`0`,`f`,
    `X`,`Q`,`ps`,`WW`,`vs`] mp_tac) IndSpec_classFieldSet_eq >> simp[oEL_def]
QED

(* Lean: Fragment.IndSpec.KS_tagOf  NestClass.lean:363 *)
Theorem IndSpec_KS_tagOf:
  !N j. IndSpec_tagOf (NestInfo_KS N) j = j
Proof
  simp[IndSpec_tagOf_def, IndSpec_nKS_def, NestInfo_KS_def, IndBase_spec_def]
QED

(* Lean: Fragment.IndSpec.classLaws_of  NestClass.lean:367 *)
Theorem IndSpec_classLaws_of:
  IndLib L ==> !SS M ls N env.
    IndSpec_NestFacts L SS M ls N ==>
    LENGTH N.args + 1 = NestInfo_nPK N ==>
    LENGTH N.lsK = LENGTH N.K.lparams ==>
    IndSpec_Scoped (NestInfo_KS N) env ==>
    SS.nest = SOME N ==> ~IndSpec_z SS ls ==> !ps.
    FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
    IndSpec_ClassLaws L SS M ls N ps
Proof
  rpt strip_tac >>
  `IndSpec_ContClause L SS M ls N ps` by metis_tac[IndSpec_contClause_of] >>
  simp[IndSpec_ClassLaws_def] >>
  `(!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
      IndSpec_ClassInv L SS M ls N ps X /\
      IndSpec_ClassIntro L SS M ls N ps X /\
      IndSpec_ClassInd L SS M ls N ps X)` suffices_by
    metis_tac[IndSpec_ContClause_def, IndSpec_ContClause_mono] >>
  gen_tac >> disch_tac >>
  `~IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS ls N)` by
    metis_tac[IndSpec_NestFacts_z_eq] >>
  `IndSpec_NoRecDep (NestInfo_KS N)` by fs[IndSpec_NestFacts_def] >>
  `IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
      (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X))` by
    metis_tac[IndSpec_NestFacts_domsBoundedK, IndSpec_adm_mem_univ] >>
  `IndSpec_classSet L SS M ls N ps X = IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
      (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) []` by
    metis_tac[IndSpec_classSet_eq_Fam] >>
  `(!c Q WW. MEM c N.K.ctors ==>
      (!y. L.Mem y (WW []) <=> L.Mem y (IndSpec_classSet L SS M ls N ps X) /\ Q y) ==>
      !fs. IndSpec_ClassFits L SS M ls N X Q ps (IndSpec_classCtor SS N c).fields fs <=>
        IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
          (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) c.fields fs)` by
    (rpt (gen_tac ORELSE disch_tac) >>
     drule_then (qspecl_then [`SS`,`M`,`ls`,`N`,`env`,`c`,`X`,`Q`,`ps`,`WW`,
       `c.fields`,`0`,`fs`] mp_tac) IndSpec_ClassFits_iff >> simp[IndSpec_classCtor_def]) >>
  qabbrev_tac `ks = IndSpec_lsK SS ls N` >>
  qabbrev_tac `kp = IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)` >>
  `IndSpec_ContOk L (NestInfo_KS N) M ks kp` by metis_tac[IndSpec_NestFacts_contOkK] >>
  `((NestInfo_KS N).toIndBase = N.K)` by simp[NestInfo_KS_def,IndBase_spec_def] >>
  `!j c. oEL j N.K.ctors = SOME c ==> MEM c N.K.ctors` by
    (simp[oEL_EQ_EL] >> metis_tac[EL_MEM]) >>
  `!j c. oEL j N.K.ctors = SOME c ==> !fs.
     IndSpec_ClassFits L SS M ls N X (\y. T) ps (IndSpec_classCtor SS N c).fields fs <=>
     IndSpec_FitsFields L (NestInfo_KS N) M ks (IndSpec_Fam L (NestInfo_KS N) M ks kp) kp c.fields fs` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `!c Q WW. _` (qspecl_then [`c`,`\y. T`,`IndSpec_Fam L (NestInfo_KS N) M ks kp`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  simp[IndSpec_ClassInv_def, IndSpec_ClassIntro_def, IndSpec_ClassInd_def] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      mp_tac (IndSpec_mem_Fam_false |> Q.INST
        [`SS` |-> `NestInfo_KS N`, `ls` |-> `ks`, `ps` |-> `kp`]) >>
      simp[IndSpec_Mem_def, IndSpec_KS_tagOf] >>
      disch_then (qspecl_then [`[]`,`x`] mp_tac) >> simp[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      `MEM c N.K.ctors` by metis_tac[] >>
      `!rho. IndSpec_idxVals L (NestInfo_KS N) M ks rho c.idx = []` by
        (qunabbrev_tac `ks` >> metis_tac[IndSpec_KS_idxVals]) >>
      mp_tac (IndSpec_ctorVal_mem_Fam |> Q.INST
        [`SS` |-> `NestInfo_KS N`, `ls` |-> `ks`, `ps` |-> `kp`]) >>
      simp[IndSpec_ctorVal_def, IndSpec_KS_tagOf] >>
      disch_then (qspecl_then [`j`,`c`] mp_tac) >> simp[] >>
      disch_then (qspec_then `fs` mp_tac) >> metis_tac[])
  >- (gen_tac >> disch_tac >>
      mp_tac (IndSpec_Fam_induction |> Q.INST
        [`SS` |-> `NestInfo_KS N`, `ls` |-> `ks`, `ps` |-> `kp`]) >>
      simp[] >> disch_then (qspec_then `\iss y. Q y` mp_tac) >> simp[] >>
      impl_tac
      >- (simp[IndSpec_Inst_def, IndSpec_ctorVal_def, IndSpec_KS_tagOf] >>
          rpt gen_tac >>
          disch_then (qx_choosel_then [`j`,`c`,`fs`] strip_assume_tac) >>
          gvs[] >>
          qpat_x_assum `!j c fs. _` (qspecl_then [`j`,`c`,`fs`] mp_tac) >> simp[] >>
          disch_then irule >>
          qpat_x_assum `!c Q WW. _`
            (qspecl_then [`c`, `\y. L.Mem y (IndSpec_Fam L (NestInfo_KS N) M ks kp []) /\ Q y`,
              `\iss. L.sep (IndSpec_Fam L (NestInfo_KS N) M ks kp iss) Q`] mp_tac) >>
          `!A P y. L.Mem y (L.sep A P) <=> L.Mem y A /\ P y` by
            fs[IndLib_def, UnivLib_def, SetLib_def] >>
          `MEM c N.K.ctors` by metis_tac[] >>
          simp[CONJ_ASSOC] >>
          disch_then (qspec_then `fs` mp_tac) >> fs[ETA_THM])
      >- (disch_then (qspec_then `[]` mp_tac) >> simp[]))
QED
