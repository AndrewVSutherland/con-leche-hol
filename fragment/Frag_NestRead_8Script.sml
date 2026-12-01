Theory Frag_NestRead_8
Libs intLib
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
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3 Frag_NestRead_4
  Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7

Theorem minorK_extra_lookup:
  IndLib L ==> 2 <= oo ==> LENGTH os = oo ==>
  consList xs (consList ys (consList os r))
    (LENGTH xs + LENGTH ys + oo - 2) = List_getD os (oo - 2) L.pt
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `LENGTH xs + LENGTH ys + oo - 2 = (oo - 2 + LENGTH ys) + LENGTH xs` by
    intLib.ARITH_TAC >>
  PURE_ASM_REWRITE_TAC[consList_ge] >>
  irule IndSpec_consList_getD >> simp[] >> intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.Reader₂.minorOkK_of_fits  NestRead.lean:1301 *)
Theorem IndSpec_Reader2_minorOkK_of_fits:
  !SS N (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader2 L env SS M phi M' phi' ==> SS.nest = SOME N ==>
  IndSpec_NestFacts L SS M (MAP phi SS.toIndBase.lparams) N ==> IndSpec_Scoped (NestInfo_KS N) env ==>
  (!j c. oEL j N.K.ctors = SOME c ==> !ls'. M c.name ls' = IndSpec_ctorSet L (NestInfo_KS N) M ls' j c) ==>
  (!j c. oEL j N.K.ctors = SOME c ==> IS_SOME (Env_findQ env c.name)) ==>
  ~IndSpec_z SS (MAP phi SS.toIndBase.lparams) ==>
  !ps rho m1 m mins minsK. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  LENGTH mins = IndSpec_n SS ==> LENGTH minsK = NestInfo_nK N ==>
  (!c. MEM c N.K.ctors ==> CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)) ==>
  IndSpec_NestFit L SS M phi ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==>
  FitsVals L M' phi' (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==>
  CtxWD L M' phi' (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) ==>
  !j c. oEL j N.K.ctors = SOME c ==>
  !fs. IndSpec_ClassFits L SS M (MAP phi SS.toIndBase.lparams) N (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) (\x. T) ps (IndSpec_classCtor SS N c).fields fs ==>
  !ihs. ListRel (IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps <| m := m; m1 := m1; mins := mins; minsK := minsK |> fs)
    (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==>
  L.Mem (appList L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ ihs))
    (appList L m1 [L.tag j (L.tuple (REVERSE fs))]) /\
  SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ ihs)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `UnivLib L` by fs[IndLib_def] >>
  `SetLib L` by fs[UnivLib_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi'` by
    fs[IndSpec_Reader2_def] >>
  `j < LENGTH N.K.ctors /\ MEM c N.K.ctors` by
    fs[oEL_EQ_EL, EL_MEM] >>
  `CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)` by
    (first_x_assum irule >> asm_rewrite_tac[]) >>
  qabbrev_tac `cc = IndSpec_classCtor SS N c` >>
  `!i f. oEL i cc.fields = SOME f ==>
    IndSpec_fieldScoped SS env (LENGTH cc.fields - 1 - i) f` by
    (qunabbrev_tac `cc` >> metis_tac[IndSpec_classCtor_fieldScoped]) >>
  `LENGTH fs = LENGTH cc.fields` by
    (qunabbrev_tac `cc` >> metis_tac[IndSpec_ClassFits_length]) >>
  `LENGTH (REVERSE ihs) = LENGTH (CtorSpec_recFields cc)` by
    (qpat_x_assum `ListRel _ _ _` (mp_tac o MATCH_MP IndSpec_ListRel_length') >> simp[]) >>
  qabbrev_tac `B = consList (mins ++ [m1; m]) (consList ps rho)` >>
  qabbrev_tac `ms = DROP (LENGTH N.K.ctors - j) minsK` >>
  qabbrev_tac `os = ms ++ (mins ++ [m1; m])` >>
  qabbrev_tac `E = consList ms B` >>
  qabbrev_tac `oo = 2 + IndSpec_n SS + j` >>
  `LENGTH ms = j` by
    (simp[Abbr`ms`] >> fs[NestInfo_nK_def] >> intLib.ARITH_TAC) >>
  `LENGTH os = oo /\ 2 <= oo` by
    (simp[Abbr`os`, Abbr`oo`] >> intLib.ARITH_TAC) >>
  `E = consList os (consList ps rho)` by
    simp[Abbr`E`, Abbr`os`, Abbr`B`, consList_append] >>
  `L.Mem (IndSpec_minorKAt L N minsK j) (interp L M' phi' E (IndSpec_minorTyK SS N c j))` by
    (qpat_x_assum `FitsVals L M' phi' B (IndSpec_minorsCtxK SS N) minsK`
      (assume_tac o REWRITE_RULE[IndSpec_minorsCtxK_eq]) >>
     qspecl_then [`L`,`M'`,`phi'`,`IndSpec_minorTyK SS N`,`N.K.ctors`,`0`,`B`,`minsK`]
       mp_tac IndSpec_fits_ctxFrom >>
     simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr`E`, Abbr`ms`, IndSpec_minorKAt_def, NestInfo_nK_def]) >>
  `WellDenoted L M' phi' E (IndSpec_minorTyK SS N c j)` by
    (qpat_x_assum `FitsVals L M' phi' B (IndSpec_minorsCtxK SS N) minsK`
      (assume_tac o REWRITE_RULE[IndSpec_minorsCtxK_eq]) >>
     qpat_x_assum `CtxWD L M' phi' B (IndSpec_minorsCtxK SS N)`
      (assume_tac o REWRITE_RULE[IndSpec_minorsCtxK_eq]) >>
     qspecl_then [`L`,`M'`,`phi'`,`IndSpec_minorTyK SS N`,`N.K.ctors`,`0`,`B`,`minsK`]
       mp_tac IndSpec_wd_ctxFrom >>
     simp[] >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr`E`, Abbr`ms`]) >>
  `List_getD os (oo - 1) L.pt = m /\ List_getD os (oo - 2) L.pt = m1` by
    (`oo - 1 = LENGTH (ms ++ mins) + 1 /\ oo - 2 = LENGTH (ms ++ mins)` by
       (simp[Abbr`oo`] >> intLib.ARITH_TAC) >>
     qpat_x_assum `oo - 1 = _` (fn h => PURE_REWRITE_TAC[h]) >>
     qpat_x_assum `oo - 2 = _` (fn h => PURE_REWRITE_TAC[h]) >>
     qspecl_then [`L`,`ms ++ mins`,`m1`,`m`] mp_tac IndSpec_getD_append_two >>
     simp[Abbr`os`, APPEND_ASSOC]) >>
  `FitsVals L M' phi' E (IndSpec_fieldCtxAt SS cc oo) fs` by
    (simp[IndSpec_fieldCtxAt_def, FitsVals_liftCtx_liftN] >>
     `IndSpec_adm L SS (MAP phi SS.toIndBase.lparams)
         (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps
           (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) =
        IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps
           (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)` by
       metis_tac[IndSpec_Reader_admAt] >>
     `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
        (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps cc.fields fs` by
       (qunabbrev_tac `cc` >> fs[IndSpec_classCtor_def] >>
        metis_tac[IndSpec_ClassFits_iff_FitsFields]) >>
     metis_tac[IndSpec_Reader_fits_fieldCtx]) >>
  `FitsVals L M' phi' (consList fs E) (IndSpec_ihCtxAt cc oo) (REVERSE ihs)` by
    (`0 < oo` by intLib.ARITH_TAC >>
     qspecl_then [`SS`,`L`,`M`,`phi`,`env`,`M'`,`phi'`,`IndSpec_Fam L SS M`]
       mp_tac IndSpec_Reader_fits_ihCtxAux' >>
     rpt (impl_tac >- simp[]) >> disch_then (qspec_then `cc` mp_tac) >>
     (impl_tac >- simp[]) >> disch_then (qspecl_then [`oo`,`fs`,`os`,`ps`,`rho`] mp_tac) >>
     rpt (impl_tac >- simp[]) >>
     disch_then (qspec_then `<| m := m; m1 := m1; mins := mins; minsK := minsK |>` mp_tac) >>
     rpt (impl_tac >- simp[]) >> disch_then (qspec_then `CtorSpec_recFields cc` mp_tac) >>
     (impl_tac >- simp[]) >> disch_then (qspecl_then [`ihs`,`0`,`[]`] mp_tac) >>
     simp[IndSpec_ihCtxAt_eq, consList_def]) >>
  qabbrev_tac `G = IndSpec_ihCtxAt cc oo ++ IndSpec_fieldCtxAt SS cc oo` >>
  `FitsVals L M' phi' E G (REVERSE ihs ++ fs)` by
    (simp[Abbr`G`, FitsVals_append, IndSpec_ihCtxAt_eq, IndSpec_length_ihCtxAux] >>
     fs[IndSpec_ihCtxAt_eq]) >>
  qabbrev_tac `body = Expr_mkAppN
    (Expr_bvar (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + oo - 2))
    [Expr_mkAppN (Expr_const c.name N.lsK)
      (IndSpec_classArgs SS N (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + oo) ++
       Expr_varsAt (LENGTH (CtorSpec_recFields cc)) (LENGTH cc.fields))]` >>
  `IndSpec_minorTyK SS N c j = Expr_mkPis G body` by
    simp[IndSpec_minorTyK_def, Abbr`G`, Abbr`body`, Abbr`oo`, Abbr`cc`] >>
  `L.Mem (IndSpec_minorKAt L N minsK j)
      (piCtx L M' phi' E G (\r. interp L M' phi' r body))` by
    (qpat_x_assum `L.Mem _ (interp _ _ _ _ _)` mp_tac >>
     simp[interp_mkPis]) >>
  `CtxTy L M' phi' E G` by
    (irule CtxWD_ty >> simp[] >>
     qpat_x_assum `WellDenoted _ _ _ _ _` mp_tac >>
     simp[WellDenoted_mkPis]) >>
  `interp L M' phi' (consList (REVERSE ihs) (consList fs (consList os (consList ps rho))))
     (Expr_mkAppN (Expr_const c.name N.lsK)
       (IndSpec_classArgs SS N (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + oo) ++
        Expr_varsAt (LENGTH (CtorSpec_recFields cc)) (LENGTH cc.fields))) =
      L.tag j (L.tuple (REVERSE fs))` by
    (qunabbrev_tac `cc` >>
     qspecl_then [`SS`,`N`,`L`,`M`,`phi`,`env`,`M'`,`phi'`] mp_tac
       IndSpec_Reader_classCtorApp_eq >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE simp[])) >> disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     (impl_tac >- simp[]) >> disch_then (qspecl_then [`oo`,`LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c))`,
       `REVERSE ihs`,`fs`,`os`,`ps`,`rho`] mp_tac) >> simp[]) >>
  `consList (REVERSE ihs) (consList fs (consList os (consList ps rho)))
     (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + oo - 2) = m1` by
    (qpat_x_assum `LENGTH (REVERSE ihs) = _` (SUBST1_TAC o SYM) >>
     qpat_x_assum `LENGTH fs = _` (SUBST1_TAC o SYM) >>
     qpat_x_assum `List_getD os (oo - 2) L.pt = m1` (SUBST1_TAC o SYM) >>
     irule minorK_extra_lookup >> simp[]) >>
  conj_tac >| [
    `interp L M' phi' (consList (REVERSE ihs ++ fs) E) body =
        appList L m1 [L.tag j (L.tuple (REVERSE fs))]` suffices_by
      (disch_tac >>
       qpat_x_assum `SetLib L` (fn th =>
         qspecl_then [`M'`,`phi'`,`E`,`G`,`\r. interp L M' phi' r body`,
           `IndSpec_minorKAt L N minsK j`,`REVERSE ihs ++ fs`]
           mp_tac (MATCH_MP appList_mem_of_piCtx th)) >>
       simp[REVERSE_APPEND]) >>
    simp[Abbr`body`, consList_append, Once interp_mkAppN_appList, interp_bvar] >> fs[],
    `SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE (REVERSE ihs ++ fs))` by
      metis_tac[spineOk_of_piCtx] >>
    fs[REVERSE_APPEND]
  ]
QED
