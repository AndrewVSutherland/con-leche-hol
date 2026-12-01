Theory Frag_NestRead_7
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
  Frag_NestRead_5 Frag_NestRead_6

(* Lean: Fragment.IndSpec.Reader₂.minorOkN_of_fits  NestRead.lean:1206 *)
Theorem IndSpec_Reader2_minorOkN_of_fits:
  !SS (L : 'V lib) M phi env M' phi'. IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==>
  Env_findQ env SS.toIndBase.name = NONE ==>
  !ps rho m1 m mins. LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  LENGTH mins = IndSpec_n SS ==>
  (!c. MEM c SS.toIndBase.ctors ==> CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields)) ==>
  IndSpec_NestFit L SS M phi ==>
  FitsVals L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
  CtxWD L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) ==>
  !j c. oEL j SS.toIndBase.ctors = SOME c ==>
  !fs. IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs ==>
  !ihs. ListRel (IndSpec_IhTypedN L SS M (MAP phi SS.toIndBase.lparams) ps <| m := m; m1 := m1; mins := mins; minsK := [] |> fs)
    (CtorSpec_recFields c) ihs ==>
  L.Mem (appList L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs))
    (appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++
      [IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j fs])) /\
  SpineOk L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by (fs[IndLib_def, UnivLib_def] >> NO_TAC) >>
  `j < IndSpec_n SS /\ MEM c SS.toIndBase.ctors` by
    fs[IndSpec_n_def, oEL_EQ_EL, EL_MEM] >>
  `(!i f. oEL i c.fields = SOME f ==>
    IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f)` by
    metis_tac[IndSpec_Scoped_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi'` by
    fs[IndSpec_Reader2_def] >>
  qabbrev_tac `E = consList [m1; m] (consList ps rho)` >>
  qabbrev_tac `minsE = DROP (IndSpec_n SS - j) mins` >>
  `LENGTH minsE = j` by (simp[Abbr`minsE`] >> numLib.ARITH_TAC) >>
  `L.Mem (IndSpec_minorAt L SS mins j)
      (interp L M' phi' (consList minsE E) (IndSpec_minorTyN SS c j))` by
    (qspecl_then [`L`,`M'`,`phi'`,`IndSpec_minorTyN SS`,
                 `SS.toIndBase.ctors`,`0`,`E`,`mins`]
       mp_tac IndSpec_fits_ctxFrom >>
     simp[GSYM IndSpec_minorsCtxN_eq] >>
     disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr`minsE`,IndSpec_minorAt_def,IndSpec_n_def]) >>
  `WellDenoted L M' phi' (consList minsE E) (IndSpec_minorTyN SS c j)` by
    (qspecl_then [`L`,`M'`,`phi'`,`IndSpec_minorTyN SS`,
                 `SS.toIndBase.ctors`,`0`,`E`,`mins`]
       mp_tac IndSpec_wd_ctxFrom >>
     simp[GSYM IndSpec_minorsCtxN_eq] >>
     disch_then (qspecl_then [`j`,`c`] mp_tac) >>
     simp[Abbr`minsE`,IndSpec_n_def]) >>
  qabbrev_tac `os = minsE ++ [m1; m]` >>
  `consList os (consList ps rho) = consList minsE E` by
    simp[Abbr`os`,Abbr`E`,consList_append] >>
  `LENGTH os = 2 + j` by simp[Abbr`os`,ADD_COMM] >>
  `List_getD os (2 + j - 1) L.pt = m /\
   List_getD os (2 + j - 2) L.pt = m1` by
    (qspecl_then [`L`,`minsE`,`m1`,`m`] mp_tac IndSpec_getD_append_two >>
     simp[Abbr`os`,ADD_COMM]) >>
  `CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by metis_tac[] >>
  `(FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs <=>
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
      (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs) /\
   (IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
      (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs ==>
    !k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
          IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f)` by
    (irule IndSpec_Reader_fits_fieldCtx >> metis_tac[]) >>
  `FitsVals L M' phi' (consList minsE E) (IndSpec_fieldCtxAt SS c (2 + j)) fs` by
    (qpat_x_assum `consList os (consList ps rho) = consList minsE E`
       (fn th => rewrite_tac [GSYM th]) >>
     drule_then (qspecl_then [`M'`,`phi'`,`2 + j`,`os`,`ps`,`rho`,
                     `IndSpec_fieldCtx SS c.fields`,`fs`] mp_tac) FitsVals_liftCtx_liftN >>
     simp[IndSpec_fieldCtxAt_def]) >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH ihs = LENGTH (CtorSpec_recFields c)` by metis_tac[IndSpec_ListRel_length'] >>
  `FitsVals L M' phi' (consList fs (consList minsE E))
      (IndSpec_ihCtxAt c (2 + j)) (REVERSE ihs)` by
    (qpat_x_assum `consList os (consList ps rho) = consList minsE E`
       (fn th => rewrite_tac [GSYM th,IndSpec_ihCtxAt_eq]) >>
     mp_tac (IndSpec_Reader_fits_ihCtxAux' |>
       Q.SPECL [`SS`,`L`,`M`,`phi`,`env`,`M'`,`phi'`,`IndSpec_Fam L SS M`] |>
       UNDISCH_ALL |> Q.SPEC `c` |> UNDISCH_ALL |>
       Q.SPECL [`2+j`,`fs`,`os`,`ps`,`rho`] |> UNDISCH_ALL |>
       Q.SPEC `<|m:=m;m1:=m1;mins:=mins;minsK:=[]|>` |> UNDISCH_ALL |>
       Q.SPEC `CtorSpec_recFields c` |> UNDISCH_ALL |>
       Q.SPECL [`ihs`,`0`,`[]`] |> DISCH_ALL) >>
     asm_rewrite_tac [] >> simp[consList_def]) >>
  `FitsVals L M' phi' (consList minsE E)
     (IndSpec_ihCtxAt c (2 + j) ++ IndSpec_fieldCtxAt SS c (2 + j)) (REVERSE ihs ++ fs)` by
    (drule_then (qspecl_then [`M'`,`phi'`,`consList minsE E`,
       `IndSpec_ihCtxAt c (2 + j)`,`IndSpec_fieldCtxAt SS c (2 + j)`,
       `REVERSE ihs`,`fs`] mp_tac) FitsVals_append >>
     simp[IndSpec_ihCtxAt_eq,IndSpec_length_ihCtxAux]) >>
  qabbrev_tac `body = Expr_mkAppN
      (Expr_bvar (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + (2 + j) - 1))
      (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) (LENGTH (CtorSpec_recFields c)) (2 + j) 0) c.idx ++
       [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
          (Expr_varsAt (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + (2 + j)) (IndSpec_nP SS) ++
           Expr_varsAt (LENGTH (CtorSpec_recFields c)) (LENGTH c.fields))])` >>
  `interp L M' phi' (consList (REVERSE ihs) (consList fs (consList minsE E))) body =
    appList L m (REVERSE (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams)
      (consList fs (envP L ps)) c.idx) ++ [IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j fs])` by
    (qpat_x_assum `consList os (consList ps rho) = consList minsE E`
       (fn th => simp[Abbr`body`,GSYM th]) >>
     mp_tac (Q.INST [`ihsE` |-> `(REVERSE ihs : 'V list)`, `oo` |-> `2+j`,
                     `nIh` |-> `LENGTH (CtorSpec_recFields c)`]
                    (Q.INST_TYPE [`:α` |-> `:'V`] IndSpec_Reader2_read_concl)) >>
     asm_rewrite_tac [] >> simp[] >> metis_tac[]) >>
  qabbrev_tac `Gamma = IndSpec_ihCtxAt c (2+j) ++ IndSpec_fieldCtxAt SS c (2+j)` >>
  `IndSpec_minorTyN SS c j = Expr_mkPis Gamma body` by
    simp[IndSpec_minorTyN_def,Abbr`Gamma`,Abbr`body`] >>
  `CtxTy L M' phi' (consList minsE E) Gamma` by
    (irule CtxWD_ty >> simp[] >>
     qpat_x_assum `WellDenoted L M' phi' (consList minsE E) (IndSpec_minorTyN SS c j)` mp_tac >>
     simp[WellDenoted_mkPis]) >>
  `L.Mem (IndSpec_minorAt L SS mins j)
    (piCtx L M' phi' (consList minsE E) Gamma (\r. interp L M' phi' r body))` by
    (qpat_x_assum `L.Mem (IndSpec_minorAt L SS mins j)
       (interp L M' phi' (consList minsE E) (IndSpec_minorTyN SS c j))` mp_tac >>
     simp[interp_mkPis]) >>
  conj_tac
  >- (drule_then (qspecl_then [`M'`,`phi'`,`consList minsE E`,`Gamma`,
                      `\r. interp L M' phi' r body`,`IndSpec_minorAt L SS mins j`,`REVERSE ihs ++ fs`]
                  mp_tac) appList_mem_of_piCtx >> simp[REVERSE_APPEND,consList_append]) >>
  `SpineOk L (IndSpec_minorAt L SS mins j) (REVERSE (REVERSE ihs ++ fs))` by
    (irule spineOk_of_piCtx >> metis_tac[]) >>
  fs[REVERSE_APPEND]
QED
