Theory Frag_NestIota_5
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
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4

(* Lean: Fragment.IndSpec.Reader₂.minorOkK_of_fits_prop  NestIota.lean:927 *)
Theorem IndSpec_Reader2_minorOkK_of_fits_prop:
  IndLib (L : 'V lib) ==>
  !env SS N M phi M' phi'. IndSpec_Scoped SS env ==>
  IndSpec_Reader2 L env SS M phi M' phi' ==>
  (SS.nest = SOME N) ==>
  IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (!j c. (oEL j N.K.ctors = SOME c) ==> !ls'. M c.name ls' = IndSpec_ctorSet L (NestInfo_KS N) M ls' j c) ==>
  (!j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env c.name)) ==>
  IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==> !ps rho m1 m mins minsK. (LENGTH ps = IndSpec_nP SS) ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> (LENGTH
    mins = IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> (!c. MEM c N.K.ctors ==> CtxWD L M' phi'
    (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)) ==> FitsVals L M (IndSpec_psi
    SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi
    SS.toIndBase.lparams) N ps) ==> IndSpec_NestFit L SS M phi ==> FitsVals L M' phi' (consList (mins ++ [m1;
    m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==> CtxWD L M' phi' (consList (mins ++ [m1; m])
    (consList ps rho)) (IndSpec_minorsCtxK SS N) ==> !j c. (oEL j N.K.ctors = SOME c) ==> !fs.
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi
    SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==> !ihs. ListRel (IndSpec_IhTypedN L SS
    M (MAP phi SS.toIndBase.lparams) ps <| m := m; m1 := m1; mins := mins; minsK := minsK |> fs)
    (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==> (L.Mem (appList L (IndSpec_minorKAt L N minsK j)
    (REVERSE fs ++ ihs)) (appList L m1 [L.pt]) /\ SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++
    ihs))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  fs[IndSpec_Reader2_def, IndSpec_minorsCtxK_eq] >>
  `j < NestInfo_nK N /\ MEM c N.K.ctors` by
    (fs[NestInfo_nK_def, oEL_EQ_EL] >> metis_tac[MEM_EL]) >>
  `IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N)` by
    metis_tac[IndSpec_NestFacts_z_eq] >>
  qabbrev_tac `cc = IndSpec_classCtor SS N c` >>
  `!i f. oEL i cc.fields = SOME f ==>
     IndSpec_fieldScoped SS env (LENGTH cc.fields - 1 - i) f` by
     (qunabbrev_tac `cc` >> metis_tac[IndSpec_classCtor_fieldScoped]) >>
  `CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS cc.fields)` by
     (qunabbrev_tac `cc` >> res_tac) >>
  qabbrev_tac `minsE = DROP (NestInfo_nK N - j) minsK` >>
  `LENGTH minsE = j` by
    (qunabbrev_tac `minsE` >> fs[LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac `E = consList (mins ++ [m1;m]) (consList ps rho)` >>
  `L.Mem (IndSpec_minorKAt L N minsK j)
     (interp L M' phi' (consList minsE E) (IndSpec_minorTyK SS N c j))` by
    (mp_tac (Q.SPECL [`L`,`M'`,`phi'`,`IndSpec_minorTyK SS N`,`N.K.ctors`,`0`,`E`,`minsK`]
                    IndSpec_fits_ctxFrom) >>
     simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr `minsE`, IndSpec_minorKAt_def, NestInfo_nK_def]) >>
  `WellDenoted L M' phi' (consList minsE E) (IndSpec_minorTyK SS N c j)` by
    (mp_tac (Q.SPECL [`L`,`M'`,`phi'`,`IndSpec_minorTyK SS N`,`N.K.ctors`,`0`,`E`,`minsK`]
                    IndSpec_wd_ctxFrom) >>
     simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr `minsE`, NestInfo_nK_def]) >>
  qabbrev_tac `os = minsE ++ mins ++ [m1;m]` >>
  qabbrev_tac `oo = 2 + IndSpec_n SS + j` >>
  `consList minsE E = consList os (consList ps rho)` by
    simp[Abbr `E`, Abbr `os`, consList_append] >>
  `LENGTH os = oo` by (fs[Abbr `os`, Abbr `oo`] >> decide_tac) >>
  `oo - 1 = LENGTH (minsE ++ mins) + 1 /\ oo - 2 = LENGTH (minsE ++ mins)` by
    (fs[Abbr `oo`] >> decide_tac) >>
  `List_getD os (oo - 1) L.pt = m /\ List_getD os (oo - 2) L.pt = m1` by
    (mp_tac (Q.SPECL [`L`,`minsE ++ mins`,`m1`,`m`] IndSpec_getD_append_two) >>
     simp[Abbr `os`]) >>
  `LENGTH fs = LENGTH cc.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH (REVERSE ihs) = LENGTH (CtorSpec_recFields cc)` by
    (simp[] >> metis_tac[IndSpec_ListRel_length']) >>
  `FitsVals L M' phi' (consList os (consList ps rho)) (IndSpec_fieldCtxAt SS cc oo) fs` by
    (simp[IndSpec_fieldCtxAt_def, FitsVals_liftCtx_liftN] >>
     mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`, `M` |-> `M`,
                      `phi` |-> `phi`, `FF` |-> `IndSpec_Fam L SS M`, `M'` |-> `M'`,
                      `phi'` |-> `phi'`, `fields` |-> `cc.fields`, `ps` |-> `ps`,
                      `rho` |-> `rho`, `vs` |-> `fs`] (INST_TYPE [alpha |-> mk_vartype "'V"] IndSpec_Reader_fits_fieldCtx)) >> simp[]) >>
  `0 < oo /\ 2 <= oo` by simp[Abbr `oo`] >>
  `FitsVals L M' phi' (consList fs (consList os (consList ps rho)))
     (IndSpec_ihCtxAt cc oo) (REVERSE ihs)` by
    (mp_tac (Q.SPECL [`SS`,`L:'V lib`,`M`,`phi`,`env`,`M'`,`phi'`,`IndSpec_Fam L SS M`]
      IndSpec_Reader_fits_ihCtxAux') >>
     disch_then (fn th =>
       first_assum (fn hl => first_assum (fn hr =>
       mp_tac (Q.SPEC `cc` (MP (MP th hl) hr))))) >>
     disch_then (fn th => first_assum (fn h =>
       mp_tac (Q.SPECL [`oo`,`fs`,`os`,`ps`,`rho`] (MP th h)))) >>
     simp[] >> disch_then (qspec_then `<|m := m; m1 := m1; mins := mins; minsK := minsK|>` mp_tac) >>
     simp[] >> disch_then (qspec_then `CtorSpec_recFields cc` mp_tac) >>
     simp[] >> disch_then (qspecl_then [`ihs`,`[]`] mp_tac) >>
     simp[IndSpec_ihCtxAt_eq, consList_nil]) >>
  qabbrev_tac `G = IndSpec_ihCtxAt cc oo ++ IndSpec_fieldCtxAt SS cc oo` >>
  `FitsVals L M' phi' (consList os (consList ps rho)) G (REVERSE ihs ++ fs)` by
    (`LENGTH (REVERSE ihs) = LENGTH (IndSpec_ihCtxAt cc oo)` by
      simp[IndSpec_ihCtxAt_eq, IndSpec_length_ihCtxAux] >>
     simp[Abbr `G`, FitsVals_append]) >>
  qabbrev_tac `nFields = LENGTH cc.fields` >>
  qabbrev_tac `ni = LENGTH (CtorSpec_recFields cc)` >>
  qabbrev_tac `ctor = Expr_mkAppN (Expr_const c.name N.lsK)
      (IndSpec_classArgs SS N (ni + nFields + oo) ++ Expr_varsAt ni nFields)` >>
  qabbrev_tac `body = Expr_mkAppN (Expr_bvar (ni + nFields + oo - 2)) [ctor]` >>
  `IndSpec_minorTyK SS N c j = Expr_mkPis G body` by
    simp[IndSpec_minorTyK_def, Abbr `G`, Abbr `body`, Abbr `ctor`, Abbr `ni`, Abbr `nFields`, Abbr `oo`, Abbr `cc`] >>
  `L.Mem (IndSpec_minorKAt L N minsK j)
    (piCtx L M' phi' (consList os (consList ps rho)) G (\r. interp L M' phi' r body))` by
    (qpat_x_assum `L.Mem _ (interp L M' phi' _ _)` mp_tac >>
     simp[interp_mkPis]) >>
  `CtxTy L M' phi' (consList os (consList ps rho)) G` by
    (qpat_x_assum `WellDenoted L M' phi' _ _` mp_tac >>
     simp[WellDenoted_mkPis] >> strip_tac >> irule CtxWD_ty >> simp[]) >>
  conj_tac
  >- (`IS_SOME (Env_findQ env c.name)` by res_tac >>
      `M c.name (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N) = L.pt` by
        metis_tac[IndSpec_KS_ctorSet_eq_pt] >>
      qabbrev_tac `envAll = consList (REVERSE ihs) (consList fs (consList os (consList ps rho)))` >>
      `interp L M' phi' envAll ctor = L.pt` by
        (mp_tac (Q.SPECL [`env`,`SS`,`N`,`M`,`phi`,`M'`,`phi'`]
         (MATCH_MP IndSpec_Reader_classCtorApp_read (ASSUME ``IndLib (L:'V lib)``))) >>
         disch_then (fn th => first_assum (fn hs => first_assum (fn hr =>
           first_assum (fn hn => mp_tac (Q.SPEC `c` (MP (MP (MP th hs) hr) hn)))))) >>
         disch_then (fn th => first_assum (fn h =>
           mp_tac (Q.SPECL [`oo`,`ni`,`REVERSE ihs`,`fs`,`os`,`ps`,`rho`] (MP th h)))) >>
         simp[Abbr `ctor`, Abbr `envAll`, Abbr `nFields`, Abbr `cc`, appList_pt]) >>
      `envAll (ni + nFields + oo - 2) = m1` by
        (`ni + nFields + oo - 2 = ((oo - 2) + nFields) + ni /\ oo - 2 < LENGTH os` by
           (fs[Abbr `oo`] >> decide_tac) >>
         qpat_x_assum `ni + nFields + oo - 2 = _` (fn hi =>
         qpat_x_assum `LENGTH (REVERSE ihs) = ni` (fn hn =>
         qpat_x_assum `LENGTH fs = nFields` (fn hf =>
         qpat_x_assum `Abbrev (envAll = _)` (fn he =>
           ONCE_REWRITE_TAC [hi] >>
           PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] he, GSYM hn, GSYM hf, consList_ge] >>
           qpat_x_assum `oo - 2 < LENGTH os` (fn hb =>
           qpat_x_assum `IndLib L` (fn hl =>
             PURE_REWRITE_TAC [MATCH_MP (MATCH_MP IndSpec_consList_getD hl) hb] >>
             first_assum ACCEPT_TAC))))))) >>
      `interp L M' phi' envAll body = appList L m1 [L.pt]` by
        simp[Abbr `body`, interp_mkAppN_appList, interp_bvar] >>
      mp_tac (Q.SPECL [`M'`,`phi'`,`consList os (consList ps rho)`,`G`,`\r. interp L M' phi' r body`,
                       `IndSpec_minorKAt L N minsK j`,`REVERSE ihs ++ fs`]
                  (MATCH_MP appList_mem_of_piCtx (ASSUME ``SetLib (L:'V lib)``))) >>
      qpat_x_assum `Abbrev (envAll = _)` (fn th =>
        simp[REVERSE_APPEND, consList_append, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]))
  >- (`SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE (REVERSE ihs ++ fs))` by
        metis_tac[spineOk_of_piCtx] >>
      fs[REVERSE_APPEND])
QED
