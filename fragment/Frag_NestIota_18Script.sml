Theory Frag_NestIota_18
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

Libs intLib

(* Lean: Fragment.IndSpec.rule1_core  NestIota.lean:2851 *)
Theorem IndSpec_rule1_core:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us usj xs ys j c. (oEL j N.K.ctors = SOME c) ==>
  (LENGTH us = LENGTH (IndSpec_rec1Info SS N).lparams) ==>
  (LENGTH usj = LENGTH (IndSpec_ctorInfo (NestInfo_KS N) c).lparams) ==> (LENGTH xs = (((IndSpec_nP SS + 2) +
    (IndSpec_n SS + NestInfo_nK N)) + 0)) ==> (LENGTH ys = (NestInfo_nPK N + LENGTH c.fields)) ==> TeleFitV L
    (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us (IndSpec_rec1Info SS
    N).type) (xs ++ [appList L (IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) usj)) ys]) ==> TeleFitV L
    (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_ctorInfo (NestInfo_KS N) c).lparams usj
    (IndSpec_ctorInfo (NestInfo_KS N) c).type) ys ==> !nd. (nd = NestInfo_nPK N) ==> (appList L (IndSpec_M3N L
    SS M N N.aux (MAP (Level_eval phi) us)) (xs ++ [appList L (IndSpec_M3N L SS M N c.name (MAP (Level_eval
    phi) usj)) ys]) <> L.pt) ==> ((appList L (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us)) (xs ++
    [appList L (IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) usj)) ys]) = appList L (interp L
    (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us (IndSpec_rule1Rhs SS N c
    j))) (TAKE ((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) xs ++ DROP nd ys)) /\ (WellDenoted L
    (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us (IndSpec_rule1Rhs SS N c j))
    /\ SpineOk L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us
    (IndSpec_rule1Rhs SS N c j))) (TAKE ((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) xs ++ DROP nd
    ys)))
Proof
  rpt (gen_tac ORELSE disch_tac) >> gvs[IndSpec_rec1Info_def, IndSpec_ctorInfo_def, TeleFitV_instL] >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  Cases_on ‘IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)’
  >- (sg ‘IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us) = L.pt’
      >- (first_assum (fn hi => first_assum (fn ho =>
            qspecl_then [‘env’,‘SS’,‘N’] mp_tac (MATCH_MP IndSpec_rec1Set_eq (CONJ hi ho)))) >>
          simp[] >> disch_then (qspec_then ‘M’ mp_tac) >> simp[] >>
          disch_then (qspecl_then [‘phi’,‘rho’,‘us’] mp_tac) >>
          simp[lamCtx_eq_pt]) >>
      qpat_x_assum ‘appList _ _ _ <> _’ mp_tac >> simp[appList_pt]) >>
  ‘IndSpec_Scoped SS env’ by metis_tac[IndSpec_OkN_scoped] >>
  ‘SS.nest = SOME N’ by metis_tac[IndSpec_OkN_nest] >>
  ‘TAKE ((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) xs = xs’ by
    simp[TAKE_LENGTH_ID_rwt] >>
  ‘LENGTH xs + 1 = LENGTH (IndSpec_rec1Ctx SS N)’ by
    (simp[IndSpec_length_rec1Ctx, IndSpec_oN_def] >> intLib.ARITH_TAC) >>
  qabbrev_tac ‘pr = Level_substVal phi (IndSpec_recLparams SS) us’ >>
  qabbrev_tac ‘pc = Level_substVal phi (NestInfo_KS N).toIndBase.lparams usj’ >>
  qabbrev_tac ‘big = appList L (IndSpec_M3N L SS M N c.name (MAP (Level_eval phi) usj)) ys’ >>
  ‘FitsVals L (IndSpec_M3N L SS M N) pr rho (IndSpec_rec1Ctx SS N) (big :: REVERSE xs)’ by
    (qpat_x_assum ‘TeleFitV _ _ _ _ (IndSpec_rec1Type _ _) _’ mp_tac >>
     simp[IndSpec_rec1Type_eq, TeleFitV_mkPis, REVERSE_APPEND]) >>
  qspecl_then [‘SS’,‘L’,‘IndSpec_M3N L SS M N’,‘pr’,‘N’,‘rho’,‘big :: REVERSE xs’]
    mp_tac IndSpec_fits_rec1Ctx_split >> simp[] >>
  disch_then (Q.X_CHOOSE_THEN ‘minsK’ (Q.X_CHOOSE_THEN ‘mins’
    (Q.X_CHOOSE_THEN ‘m1’ (Q.X_CHOOSE_THEN ‘m'’ (Q.X_CHOOSE_THEN ‘ps’ strip_assume_tac))))) >>
  ‘xs = REVERSE ps ++ [m';m1] ++ REVERSE mins ++ REVERSE minsK’ by
    (qpat_x_assum ‘REVERSE xs = _’ (mp_tac o REWRITE_RULE [REVERSE_REVERSE, REVERSE_APPEND] o AP_TERM “REVERSE : 'V list -> 'V list”) >>
     simp[REVERSE_APPEND, APPEND_ASSOC]) >>
  ‘?ps2 fs. ys = REVERSE ps2 ++ REVERSE fs /\ LENGTH ps2 = NestInfo_nPK N /\ LENGTH fs = LENGTH c.fields’ by
    (qexistsl_tac [‘REVERSE (TAKE (NestInfo_nPK N) ys)’, ‘REVERSE (DROP (NestInfo_nPK N) ys)’] >>
     simp[] >> intLib.ARITH_TAC) >>
  ‘DROP (NestInfo_nPK N) ys = REVERSE fs’ by
    simp[DROP_APPEND2] >>
  ‘IndSpec_Reader L SS env M pr (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) pr’ by
    (drule_all_then (qspec_then ‘pr’ mp_tac) IndSpec_reader3N >> simp[IndSpec_Reader2_def]) >>
  ‘!ps'. FitsVals L M (IndSpec_psi SS (MAP pr SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps' ==>
       FitsVals L M (IndSpec_psi SS (MAP pr SS.toIndBase.lparams)) (envP L ps') SS.toIndBase.indices
         (IndSpec_memberIdx L SS M (MAP pr SS.toIndBase.lparams) N ps')’ by
    (first_assum (fn hi => first_assum (fn ho => qspecl_then [‘env’,‘SS’,‘N’] mp_tac (MATCH_MP IndSpec_memberIdx_fits (CONJ hi ho)))) >> simp[] >>
     disch_then (qspec_then ‘M’ mp_tac) >> simp[] >> disch_then (qspec_then ‘pr’ ACCEPT_TAC)) >>
  ‘FitsVals L (IndSpec_M3N L SS M N) pr rho (IndSpec_rec1Ctx SS N)
     (big :: (minsK ++ mins ++ [m1;m'] ++ ps))’ by
    (qpat_x_assum ‘FitsVals _ _ _ _ _ (big :: REVERSE xs)’ mp_tac >> simp[APPEND_ASSOC]) >>
  qspecl_then [‘SS’,‘N’,‘L’,‘M’,‘pr’,‘env’,‘IndSpec_M3N L SS M N’,‘pr’] mp_tac IndSpec_Reader_fits_rec1Ctx_iff >>
  simp[] >>
  disch_then (qspecl_then [‘rho’,‘big’,‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’] mp_tac) >>
  simp[APPEND_ASSOC] >> strip_tac >> fs[] >>
  ‘big = IndSpec_ctorVal L (NestInfo_KS N) (MAP pc (NestInfo_KS N).toIndBase.lparams) j fs’ by
    (fs[markerTheory.Abbrev_def] >>
     first_assum (fn hi => first_assum (fn ho => qspecl_then [‘env’,‘SS’,‘N’] mp_tac (MATCH_MP IndSpec_ctor_appK (CONJ hi ho)))) >> simp[] >>
     disch_then (qspec_then ‘M’ mp_tac) >> simp[] >>
     disch_then (qspecl_then [‘phi’,‘rho’,‘usj’] mp_tac) >> simp[] >>
     disch_then (qspecl_then [‘j’,‘c’] mp_tac) >> simp[] >>
     disch_then (qspecl_then [‘ps2’,‘fs’] mp_tac) >> simp[]) >>
  qabbrev_tac ‘ls = MAP pr SS.toIndBase.lparams’ >>
  qabbrev_tac ‘xx = IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)’ >>
  ‘~IndSpec_z SS ls’ by
    (qunabbrev_tac ‘ls’ >> metis_tac[IndSpec_z_false_of_q]) >>
  ‘IndSpec_NestFacts L SS M ls N’ by
    (qunabbrev_tac ‘ls’ >>
     qspecl_then [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] mp_tac
       (Q.GENL [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] IndSpec_nestFacts) >> simp[] >>
     disch_then (qspec_then ‘pr’ ACCEPT_TAC)) >>
  ‘~IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS ls N)’ by
    metis_tac[IndSpec_NestFacts_z_eq] >>
  ‘L.Mem xx (L.univv (IndSpec_u0 SS ls))’ by
    (qunabbrev_tac ‘xx’ >> simp[IndSpec_Fam_mem_univ]) >>
  ‘IndSpec_adm L SS ls xx = xx’ by
    (qunabbrev_tac ‘xx’ >> qunabbrev_tac ‘ls’ >>
     qspecl_then [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] mp_tac
       (Q.GENL [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] IndSpec_fam_adm) >> simp[] >>
     disch_then (qspecl_then [‘pr’,‘ps’,‘IndSpec_memberIdx L SS M (MAP pr SS.toIndBase.lparams) N ps’] mp_tac) >> simp[]) >>
  ‘IndSpec_ClassLaws L SS M ls N ps’ by
    (qunabbrev_tac ‘ls’ >>
     qspecl_then [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] mp_tac
       (Q.GENL [‘L’,‘lo’,‘env’,‘M’,‘SS’,‘N’] IndSpec_classLaws) >> simp[] >>
     disch_then (qspec_then ‘pr’ mp_tac) >> simp[] >>
     disch_then (qspec_then ‘ps’ mp_tac) >> simp[]) >>
  ‘L.Mem big (IndSpec_classSet L SS M ls N ps xx)’ by
    (qunabbrev_tac ‘xx’ >> fs[IndSpec_classAt_def]) >>
  ‘big = L.tag j (L.tuple (REVERSE fs))’ by
    (Cases_on ‘IndSpec_z (NestInfo_KS N) (MAP pc (NestInfo_KS N).toIndBase.lparams)’
     >- (‘big = L.pt’ by fs[IndSpec_ctorVal_def] >>
         ‘IndSpec_classSet L SS M ls N ps xx =
           IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps xx) []’ by
           (qspecl_then [‘L’,‘SS’,‘M’,‘ls’,‘N’] mp_tac
              (Q.GENL [‘L’,‘SS’,‘M’,‘ls’,‘N’] IndSpec_classSet_eq_Fam) >> simp[] >>
            disch_then (qspec_then ‘ps’ mp_tac) >> simp[] >>
            disch_then (qspec_then ‘xx’ mp_tac) >> simp[]) >>
         ‘IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps xx)’ by
           metis_tac[IndSpec_NestFacts_domsBoundedK] >>
         ‘IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps xx)’ by
           metis_tac[IndSpec_NestFacts_contOkK] >>
         ‘IndSpec_NoRecDep (NestInfo_KS N)’ by fs[IndSpec_NestFacts_def] >>
         ‘IndSpec_Mem L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps xx) [] L.pt’ by
           metis_tac[IndSpec_mem_Fam_false] >>
         fs[IndSpec_Mem_def, IndLib_def] >> metis_tac[]) >>
     fs[IndSpec_ctorVal_def, IndSpec_KS_tagOf]) >>
  ‘IndSpec_ClassFits L SS M ls N xx (\y. T) ps (IndSpec_classCtor SS N c).fields fs’ by
    (‘IndSpec_ClassInv L SS M ls N ps xx’ by fs[IndSpec_ClassLaws_def] >>
     qpat_x_assum ‘IndSpec_ClassInv _ _ _ _ _ _ _’ mp_tac >>
     simp[IndSpec_ClassInv_def] >> disch_then (qspec_then ‘big’ mp_tac) >> simp[] >>
     disch_then (Q.X_CHOOSE_THEN ‘jj’ (Q.X_CHOOSE_THEN ‘cc’ (Q.X_CHOOSE_THEN ‘ffs’ strip_assume_tac))) >>
     ‘j = jj /\ fs = ffs’ by (fs[IndLib_def] >> metis_tac[REVERSE_11]) >>
     gvs[]) >>
  ‘IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classCtor SS N c).fields fs’ by
    (qpat_x_assum ‘IndSpec_ClassFits _ _ _ _ _ _ _ _ _ _’ mp_tac >>
     qunabbrev_tac ‘xx’ >>
     simp[IndSpec_classCtor_def, IndSpec_ClassFits_iff_FitsFields]) >>
  ‘LENGTH fs = LENGTH (IndSpec_classCtor SS N c).fields’ by
    simp[IndSpec_classCtor_def, IndSpec_length_classFields] >>
  first_assum (fn hi => first_assum (fn ho => qspecl_then [‘env’,‘SS’,‘N’] mp_tac (MATCH_MP IndSpec_rule1_coreB (CONJ hi ho)))) >> simp[] >>
  disch_then (qspec_then ‘M’ mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘phi’,‘rho’,‘us’] mp_tac) >> simp[IndSpec_rec1Info_def] >>
  disch_then (qspecl_then [‘j’,‘c’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘ps’,‘mins’,‘minsK’,‘fs’,‘m'’,‘m1’] mp_tac) >>
  qunabbrev_tac ‘ls’ >> qunabbrev_tac ‘pr’ >>
  simp[IndSpec_rec1Info_def, IndSpec_ctorVal_def, IndSpec_KS_tagOf,
     REVERSE_APPEND, APPEND_ASSOC, TAKE_LENGTH_TOO_LONG] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED
