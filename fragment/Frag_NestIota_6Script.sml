Theory Frag_NestIota_6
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

Theorem NI6_setlib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem NI6_sep[local]:
  SetLib L ==> (L.Mem x (L.sep A P) <=> L.Mem x A /\ P x)
Proof
  simp[SetLib_def]
QED

Theorem NI6_sep_univ[local]:
  SetLib L ==> L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)
Proof
  simp[SetLib_def]
QED

Theorem NI6_fam_ind[local]:
  IndLib L /\ IndSpec_NoRecDep SS /\ IndSpec_DomsBounded L SS M ls ps /\
  IndSpec_ContOk L SS M ls ps /\
  (!iss x. IndSpec_Inst L SS M ls (\js. L.sep (IndSpec_Fam L SS M ls ps js) (P js)) ps iss x ==> P iss x) ==>
  !iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==> P iss x
Proof
  strip_tac >>
  mp_tac (DISCH_ALL (Q.SPEC `P` (funpow 4 UNDISCH IndSpec_Fam_induction))) >> simp[]
QED

Theorem NI6_Kpt[local]:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\ IndSpec_z SS ls /\
  L.Mem y (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_psK L SS M ls N ps X) []) ==> y = L.pt
Proof
  strip_tac >>
  `IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = 0` by
    fs[IndSpec_NestFacts_def, IndSpec_z_iff] >>
  `L.Mem (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_psK L SS M ls N ps X) []) (L.univv 0)` by
    (qpat_x_assum `IndSpec_u0 _ _ = 0` (fn th => REWRITE_TAC [GSYM th]) >> simp[IndSpec_Fam_mem_univ]) >>
  metis_tac[NI6_setlib, SetLib_eq_pt_of_mem_univ_zero]
QED

Theorem NI6_inner_ih[local]:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\ IndSpec_z SS ls /\
  LENGTH N.args + 1 = NestInfo_nPK N /\ MEM c N.K.ctors /\
  IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
    (IndSpec_psK L SS M ls N ps X) c.fields fs /\
  (!y. L.Mem y (WW []) ==> L.Mem y (IndSpec_Fam L (NestInfo_KS N) M
    (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) [])) /\
  (!y. L.Mem y (WW []) ==> ?v. L.Mem v (appList L ex.m1 [L.pt])) /\
  (!x. L.Mem x X ==> ?v. L.Mem v (appList L ex.m
    (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [x]))) /\
  MEM (k,f) (CtorSpec_recFields (IndSpec_classCtor SS N c)) ==>
  ?v. IndSpec_IhTypedN L SS M ls ps ex fs (k,f) v
Proof
  strip_tac >>
  `SetLib L` by simp[NI6_setlib] >>
  `NestInfo_Positive N /\ N.p < NestInfo_nPK N` by
    fs[IndSpec_NestFacts_def, NestInfo_Positive_def] >>
  drule mem_recFields >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`SS` |-> `SS`, `N` |-> `N`, `c` |-> `c`, `k` |-> `k`, `f` |-> `f`]
    IndSpec_classCtor_fields_get) >> simp[] >> strip_tac >>
  `k < LENGTH c.fields` by fs[IndSpec_classCtor_def, IndSpec_length_classFields] >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH (IndSpec_earlier fs k) = k` by
    (irule IndSpec_length_earlier >> decide_tac) >>
  `L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L (NestInfo_KS N) M
    (IndSpec_lsK SS ls N) WW (IndSpec_psK L SS M ls N ps X) (IndSpec_earlier fs k) f0)` by
    (irule IndSpec_FitsFields_get >> simp[] >> qexists_tac `c.fields` >> simp[]) >>
  `NestInfo_FieldPos N c.fields (LENGTH c.fields - 1 - k) f0` by
    (irule NestInfo_FieldPos_of_positive >> simp[] >> qexists_tac `c` >> simp[]) >>
  qpat_x_assum `NestInfo_FieldPos _ _ _ _` mp_tac >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - k) = k` by decide_tac >>
  Cases_on `f0` >> simp[NestInfo_FieldPos_def]
  >- (strip_tac
      >- (gvs[IndSpec_classField_def, NestInfo_isMember_self, IndSpec_fieldSet_def, interp_bvar] >>
          qpat_x_assum `L.Mem (IndSpec_fieldVal L fs k) _` mp_tac >>
          simp[IndSpec_read_memberVar] >> strip_tac >>
          simp[IndSpec_IhTypedN_def, piCtx_nil, readEnv_def, COUNT_LIST_def, appList_nil] >>
          `k <= LENGTH fs` by decide_tac >> simp[IndSpec_memberIdx_earlier] >> metis_tac[]) >>
      `~NestInfo_isMember N k (Field_ordinary E)` by simp[IndSpec_isMember_false_of_usesVar] >>
      gvs[IndSpec_classField_def, Field_isRec_def]) >>
  strip_tac >> gvs[IndSpec_classField_def] >>
  drule_then (fn th => fs[th, IndSpec_fieldSet_def, IndSpec_reflBody_def, IndSpec_idxVals_def]) piCtx_nil >>
  `IndSpec_fieldVal L fs k = L.pt` by
    (irule NI6_Kpt >> simp[] >> qexistsl_tac [`M`, `N`, `SS`, `X`, `ls`, `ps`] >> simp[]) >>
  simp[IndSpec_IhTypedN_def] >> metis_tac[]
QED

Theorem NI6_KS_base[local]:
  (NestInfo_KS N).toIndBase = N.K
Proof
  simp[NestInfo_KS_def, IndBase_spec_def]
QED

Theorem NI6_inner[local]:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\
  LENGTH N.args + 1 = NestInfo_nPK N /\ LENGTH N.lsK = LENGTH N.K.lparams /\
  IndSpec_Scoped (NestInfo_KS N) env /\ SS.nest = SOME N /\ IndSpec_z SS ls /\
  FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps /\
  (!j c. oEL j N.K.ctors = SOME c ==> !fs.
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classCtor SS N c).fields fs ==>
    !ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==>
    L.Mem (appList L (IndSpec_minorKAt L N ex.minsK j) (REVERSE fs ++ ihs)) (appList L ex.m1 [L.pt])) /\
  L.Mem X (L.univv (IndSpec_u0 SS ls)) /\
  SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) /\
  (!x. L.Mem x X ==> ?v. L.Mem v (appList L ex.m (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [x]))) /\
  L.Mem y (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_psK L SS M ls N ps X) []) ==> ?v. L.Mem v (appList L ex.m1 [L.pt])
Proof
  rpt strip_tac >>
  `SetLib L` by simp[NI6_setlib] >>
  `IndSpec_NoRecDep (NestInfo_KS N)` by fs[IndSpec_NestFacts_def] >>
  `IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X)` by
    metis_tac[IndSpec_NestFacts_domsBoundedK] >>
  `IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X)` by
    metis_tac[IndSpec_NestFacts_contOkK] >>
  mp_tac (Q.INST [`SS` |-> `NestInfo_KS N`, `ls` |-> `IndSpec_lsK SS ls N`,
    `ps` |-> `IndSpec_psK L SS M ls N ps X`, `P` |-> `\is x. ?v. L.Mem v (appList L ex.m1 [L.pt])`] NI6_fam_ind) >>
  simp[] >> impl_tac
  >- (simp[IndSpec_Inst_def, NI6_KS_base] >> rpt strip_tac >>
      `MEM c N.K.ctors` by fs[oEL_EQ_EL, EL_MEM] >>
      qabbrev_tac `WW = \is. L.sep (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
        (IndSpec_psK L SS M ls N ps X) is) (\x. ?v. L.Mem v (appList L ex.m1 [L.pt]))` >>
      `!y. L.Mem y (WW []) ==> L.Mem y (IndSpec_Fam L (NestInfo_KS N) M
        (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) [])` by
        simp[Abbr`WW`, NI6_sep] >>
      `!y. L.Mem y (WW []) ==> ?v. L.Mem v (appList L ex.m1 [L.pt])` by
        simp[Abbr`WW`, NI6_sep] >>
      `IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
        (IndSpec_psK L SS M ls N ps X) c.fields fs` by fs[] >>
      `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classCtor SS N c).fields fs` by
        (simp[IndSpec_classCtor_def] >>
         irule IndSpec_FitsFields_classFields_of_KS >> simp[] >>
         rpt conj_tac
         >- (qexistsl_tac [`c`,`0`] >> simp[])
         >- (qexists_tac `env` >> simp[]) >>
         qexistsl_tac [`WW`,`X`] >> simp[]) >>
      `?ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs)
        (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs` by
        (irule ListRel_exists_of_forall >> PairCases >> strip_tac >>
         irule NI6_inner_ih >> simp[] >> qexistsl_tac [`N`,`WW`,`X`,`c`] >> simp[] >> metis_tac[]) >>
      metis_tac[]) >>
  disch_then (qspecl_then [`[]`,`y`] mp_tac) >> simp[]
QED

Theorem NI6_classSet[local]:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\ IndSpec_z SS ls /\
  FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps /\
  L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  IndSpec_classSet L SS M ls N ps X = IndSpec_Fam L (NestInfo_KS N) M
    (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) []
Proof
  strip_tac >> drule_all IndSpec_classSet_eq_Fam >> simp[IndSpec_adm_true]
QED

Theorem NI6_refl_ih[local]:
  IndLib L /\ SetLib L /\
  (!ys. FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==>
    L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
      (IndSpec_Fam L SS M ls ps (IndSpec_idxVals L SS M ls
        (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es)) /\
    (?v. L.Mem v (appList L ex.m (REVERSE (IndSpec_idxVals L SS M ls
      (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es) ++
      [appList L (IndSpec_fieldVal L fs k) (REVERSE ys)])))) /\
  (!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
    SetLib_IsTy L (appList L ex.m (REVERSE iss ++ [t]))) ==>
  ?ih. IndSpec_IhTypedN L SS M ls ps ex fs (k,Field_reflexive tele es) ih
Proof
  strip_tac >> simp[IndSpec_IhTypedN_def] >>
  qexists_tac `lamCtx L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele
    (\rho. IndSpec_pickMem L (appList L ex.m (REVERSE (IndSpec_idxVals L SS M ls rho es) ++
      [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho))])))` >>
  irule lamCtx_mem_piCtx >> simp[] >> conj_tac >> rpt strip_tac >>
  drule_all_then (fn th => REWRITE_TAC [MATCH_MP readEnv_consList th]) FitsVals_length >>
  metis_tac[IndSpec_pickMem_mem]
QED

(* Lean: Fragment.IndSpec.motives_inhabited_prop  NestIota.lean:1034 *)
Theorem IndSpec_motives_inhabited_prop:
  IndLib (L : 'V lib) ==>
  !env SS N M ls. IndSpec_NestFacts L SS M ls N ==>
  ((LENGTH N.args + 1) = NestInfo_nPK N) ==>
  (LENGTH N.lsK = LENGTH N.K.lparams) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (SS.nest = SOME N) ==>
  IndSpec_z SS ls ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> IndSpec_NoRecDep SS ==>
    IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==> !ex. (!j c. (oEL j SS.toIndBase.ctors
    = SOME c) ==> IndSpec_MinorOkN L SS M ls ps ex j c) ==> (!j c. (oEL j N.K.ctors = SOME c) ==> !fs.
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classCtor SS N c).fields fs ==> !ihs.
    ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==>
    L.Mem (appList L (IndSpec_minorKAt L N ex.minsK j) (REVERSE fs ++ ihs)) (appList L ex.m1 [L.pt])) ==>
    (!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==> SetLib_IsTy L (appList L ex.m (REVERSE iss ++ [t])))
    ==> ((!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==> ?v. L.Mem v (appList L ex.m (REVERSE iss ++
    [t]))) /\ (!t. L.Mem t (IndSpec_classAt L SS M ls N ps) ==> ?v. L.Mem v (appList L ex.m1 [t])))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by simp[NI6_setlib] >>
  qabbrev_tac `P = \iss t. ?v. L.Mem v (appList L ex.m (REVERSE iss ++ [t]))` >>
  `!X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) ==>
    (!x. L.Mem x X ==> P (IndSpec_memberIdx L SS M ls N ps) x) ==>
    !y. L.Mem y (IndSpec_classSet L SS M ls N ps X) ==> ?v. L.Mem v (appList L ex.m1 [y])` by
    (rpt strip_tac >> fs[Abbr`P`] >>
     `IndSpec_classSet L SS M ls N ps X = IndSpec_Fam L (NestInfo_KS N) M
       (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X) []` by simp[NI6_classSet] >>
     fs[] >>
     `y = L.pt` by (irule NI6_Kpt >> simp[] >> qexistsl_tac [`M`,`N`,`SS`,`X`,`ls`,`ps`] >> simp[]) >>
     simp[] >> irule NI6_inner >> simp[] >>
     qexistsl_tac [`M`,`N`,`SS`,`X`,`env`,`ls`,`ps`,`y`] >> simp[] >> metis_tac[]) >>
  `!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==> P iss t` by
    (mp_tac (INST_TYPE [alpha |-> mk_vartype "'V"] NI6_fam_ind) >> simp[] >> impl_tac
     >- (simp[IndSpec_Inst_def] >> rpt strip_tac >>
     `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
       (irule IndSpec_FitsFields_of_sep >> simp[] >> qexists_tac `P` >> simp[]) >>
     `?ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields c) ihs` by
       (irule ListRel_exists_of_forall >> PairCases >> strip_tac >>
        drule mem_recFields >> PURE_REWRITE_TAC [FST,SND] >> strip_tac >>
        drule_all IndSpec_sep_fields >>
        Cases_on `a1` >> gvs[Field_isRec_def] >> strip_tac
        >- (irule NI6_refl_ih >> simp[] >> fs[Abbr`P`]) >>
        simp[IndSpec_IhTypedN_def] >>
        first_x_assum (qspec_then `L.sep (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
            (P (IndSpec_memberIdx L SS M ls N ps))` mp_tac) >>
        impl_tac
        >- simp[NI6_sep_univ, IndSpec_Fam_mem_univ] >>
        simp[SetLib_sep_sub, NI6_sep]) >>
     fs[Abbr`P`, IndSpec_MinorOkN_def] >> metis_tac[]) >> simp[]) >>
  conj_tac >- fs[Abbr`P`] >>
  simp[IndSpec_classAt_def] >>
  first_x_assum (qspec_then `IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` mp_tac) >>
  simp[IndSpec_Fam_mem_univ, SetLib_Sub_refl]
QED
