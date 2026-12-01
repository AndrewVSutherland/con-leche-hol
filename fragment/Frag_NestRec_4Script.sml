Theory Frag_NestRec_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3

Theorem nestrec4_setlib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem nestrec4_sep[local]:
  SetLib L ==> (L.Mem z (L.sep A P) <=> L.Mem z A /\ P z)
Proof
  simp[Once SetLib_def]
QED

Theorem nestrec4_sep_univ[local]:
  SetLib L ==> L.Mem A (L.univv n) ==> L.Mem (L.sep A P) (L.univv n)
Proof
  simp[Once SetLib_def]
QED

Theorem nestrec4_inner[local]:
  IndLib L ==> IndSpec_ClassLaws L SS M ls N ps ==>
  (!j c. oEL j N.K.ctors = SOME c ==> IndSpec_MinorOkK L SS M ls N ps ex j c) ==>
  !X x. L.Mem x (IndSpec_classSet L SS M ls N ps X) ==>
    L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)) ==>
    (!y. L.Mem y X ==> ?v. L.Mem v (appList L ex.m (REVERSE (IndSpec_memberIdx L SS M ls N ps) ++ [y]))) ==>
    ?v. L.Mem v (appList L ex.m1 [x])
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  `SetLib L` by simp[nestrec4_setlib] >>
  `IndSpec_ClassInd L SS M ls N ps X` by metis_tac[IndSpec_ClassLaws_def] >>
  qpat_x_assum `IndSpec_ClassInd L SS M ls N ps X`
    (mp_tac o Q.SPEC `\y. ?v. L.Mem v (appList L ex.m1 [y])` o REWRITE_RULE[IndSpec_ClassInd_def]) >>
  simp[] >> disch_then irule >> simp[] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  `IndSpec_ClassFits L SS M ls N
    (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
    (\y. T) ps (IndSpec_classCtor SS N c).fields fs` by
    (irule IndSpec_ClassFits_mono >> simp[IndSpec_Fam_mem_univ] >> metis_tac[]) >>
  `?ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs)
      (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs` by
    (irule ListRel_exists_of_forall >> PairCases >> rename1 `MEM (k,f) _` >> disch_tac >>
     drule mem_recFields >> simp[] >> strip_tac >>
     `L.Mem (IndSpec_fieldVal L fs k)
        (IndSpec_classFieldSet L SS M ls N X
          (\y. L.Mem y (IndSpec_classSet L SS M ls N ps X) /\
            ?v. L.Mem v (appList L ex.m1 [y])) ps (IndSpec_earlier fs k) f)` by
       (irule IndSpec_ClassFits_get >> simp[] >>
        qexists_tac `(IndSpec_classCtor SS N c).fields` >> simp[]) >>
     Cases_on `f` >> fs[Field_isRec_def,IndSpec_classFieldSet_def,IndSpec_IhTypedN_def]
     >- (rename1 `MEM (k,Field_reflexive tele es) (CtorSpec_recFields (IndSpec_classCtor SS N c))` >>
         `oEL (LENGTH (IndSpec_classCtor SS N c).fields - 1 - k)
            (IndSpec_classCtor SS N c).fields = SOME (Field_reflexive tele es)` by simp[] >>
         `?f0. Field_reflexive tele es = IndSpec_classField SS N k f0` by
           metis_tac[IndSpec_classCtor_fields_get] >>
         `tele = [] /\ es = MAP (\x. Expr_liftN k x 0) N.idx` by
           metis_tac[IndSpec_classField_reflexive] >>
         `k <= LENGTH fs` by (imp_res_tac IndSpec_ClassFits_length >> decide_tac) >>
         gvs[piCtx_nil,readEnv_def,COUNT_LIST_def,IndSpec_memberIdx_earlier] >>
         simp[Q.prove (`appList L x [] = x`, simp[appList_def])] >>
         metis_tac[IndSpec_adm_sub,SetLib_Sub_def]) >>
     gvs[nestrec4_sep] >> metis_tac[]) >>
  `IndSpec_MinorOkK L SS M ls N ps ex j c` by metis_tac[] >>
  fs[IndSpec_MinorOkK_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.motive_inhabitedN  NestRec.lean:879 *)
Theorem IndSpec_motive_inhabitedN:
  IndLib L ==>
  SS.nest = SOME N ==>
  !ps. IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==> IndSpec_ContOk L SS M ls ps ==>
  IndSpec_ClassLaws L SS M ls N ps ==> !ex.
    (!j c. oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_MinorOkN L SS M ls ps ex j c) ==>
    (!j c. oEL j N.K.ctors = SOME c ==> IndSpec_MinorOkK L SS M ls N ps ex j c) ==>
    (!iss tt. L.Mem tt (IndSpec_Fam L SS M ls ps iss) ==>
      SetLib_IsTy L (appList L ex.m (REVERSE iss ++ [tt]))) ==>
    (!iss tt. L.Mem tt (IndSpec_Fam L SS M ls ps iss) ==>
      ?v. L.Mem v (appList L ex.m (REVERSE iss ++ [tt]))) /\
    (!tt. L.Mem tt (IndSpec_classAt L SS M ls N ps) ==>
      ?v. L.Mem v (appList L ex.m1 [tt]))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  rpt (disch_tac ORELSE gen_tac) >>
  `SetLib L` by simp[nestrec4_setlib] >>
  qabbrev_tac `P = \iss x. ?v. L.Mem v (appList L ex.m (REVERSE iss ++ [x]))` >>
  `!iss x. L.Mem x (IndSpec_Fam L SS M ls ps iss) ==> P iss x` by
    (mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `M` |-> `M`, `ls` |-> `ls`,
                        `ps` |-> `ps`] IndSpec_Fam_induction) >>
     simp[] >> disch_then (match_mp_tac o Q.SPEC `P`) >>
     rpt gen_tac >> simp[IndSpec_Inst_def] >> strip_tac >> gvs[] >>
     `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
       (irule IndSpec_FitsFields_of_sep >> simp[] >> qexists_tac `P` >> simp[]) >>
     `?ihs. ListRel (IndSpec_IhTypedN L SS M ls ps ex fs) (CtorSpec_recFields c) ihs` by
       (irule ListRel_exists_of_forall >> PairCases >> rename1 `MEM (k,f) _` >> disch_tac >>
        drule mem_recFields >> simp[] >> strip_tac >>
        `oEL (LENGTH c.fields - 1 - k) c.fields = SOME f` by simp[] >>
        drule_all (Q.INST [`P` |-> `P`, `c` |-> `c`] IndSpec_sep_fields) >> disch_tac >>
        Cases_on `f` >> fs[Field_isRec_def,IndSpec_IhTypedN_def]
        >- (rename1 `MEM (k,Field_reflexive tele es) (CtorSpec_recFields c)` >>
            qexists_tac `lamCtx L M (IndSpec_psi SS ls)
               (consList (IndSpec_earlier fs k) (envP L ps)) tele (\rho'.
               IndSpec_pickMem L (appList L ex.m (REVERSE (IndSpec_idxVals L SS M ls rho' es) ++
                [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))])))` >>
            irule lamCtx_mem_piCtx >> simp[] >>
            conj_tac >> gen_tac >> disch_tac >>
            drule_all FitsVals_length >> disch_tac >>
            imp_res_tac readEnv_consList >> simp[] >>
            first_x_assum (drule_then strip_assume_tac) >>
            fs[Abbr`P`] >> metis_tac[IndSpec_pickMem_mem]) >>
        irule nestrec4_inner >> simp[] >>
        qexistsl_tac [`M`,`N`,`SS`,`L.sep
          (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
          (P (IndSpec_memberIdx L SS M ls N ps))`,`ls`,`ps`] >>
        simp[SetLib_sep_sub,IndSpec_Fam_mem_univ,nestrec4_sep_univ,nestrec4_sep] >>
        simp[Abbr`P`]) >>
     `IndSpec_MinorOkN L SS M ls ps ex j c` by metis_tac[] >>
     fs[Abbr`P`,IndSpec_MinorOkN_def] >> metis_tac[]) >>
  fs[Abbr`P`,IndSpec_classAt_def] >>
  rpt strip_tac >> irule nestrec4_inner >>
  metis_tac[IndSpec_Fam_mem_univ,SetLib_Sub_refl]
QED
