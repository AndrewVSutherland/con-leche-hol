Theory Frag_Read_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3

Theorem read4_SetLib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Theorem read4_scope_tail[local]:
  (!i f. oEL i (h::fields) = SOME f ==>
         IndSpec_fieldScoped SS env (LENGTH (h::fields) - 1 - i) f) ==>
  IndSpec_fieldScoped SS env (LENGTH fields) h /\
  (!i f. oEL i fields = SOME f ==>
         IndSpec_fieldScoped SS env (LENGTH fields - 1 - i) f)
Proof
  disch_tac >> conj_tac
  >- (first_x_assum (qspecl_then [`0`,`h`] mp_tac) >> simp[oEL_def]) >>
  rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`,`f`] mp_tac) >>
  `LENGTH (h::fields) - 1 - SUC i = LENGTH fields - 1 - i` by
    (simp[] >> numLib.ARITH_TAC) >>
  simp[oEL_def]
QED

Theorem read4_idx_split[local]:
  !vs fields h v P. LENGTH vs = LENGTH fields ==>
  ((!k f. oEL (LENGTH (h::fields) - 1 - k) (h::fields) = SOME f ==>
          k < LENGTH (h::fields) ==> P (IndSpec_earlier (v::vs) k) f) <=>
   P vs h /\
   (!k f. oEL (LENGTH fields - 1 - k) fields = SOME f ==>
          k < LENGTH fields ==> P (IndSpec_earlier vs k) f))
Proof
  rpt gen_tac >> strip_tac >>
  `IndSpec_earlier (v::vs) (LENGTH fields) = vs` by
    simp[IndSpec_earlier_def] >>
  `!k. k < LENGTH fields ==>
       oEL (LENGTH (h::fields) - 1 - k) (h::fields) =
       oEL (LENGTH fields - 1 - k) fields` by
    (rpt strip_tac >>
     `LENGTH (h::fields) - 1 - k = SUC (LENGTH fields - 1 - k)` by
       (simp[] >> numLib.ARITH_TAC) >> simp[oEL_def]) >>
  `!k. k < LENGTH fields ==> IndSpec_earlier (v::vs) k = IndSpec_earlier vs k` by
    (rpt strip_tac >> irule IndSpec_earlier_cons >> simp[]) >>
  eq_tac >> strip_tac
  >- (conj_tac
      >- (qpat_x_assum `!k f. _ ==> k < LENGTH (h::fields) ==> _`
            (qspecl_then [`LENGTH fields`,`h`] mp_tac) >> simp[oEL_def]) >>
      rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `!k f. _ ==> k < LENGTH (h::fields) ==> _`
        (qspecl_then [`k`,`f`] mp_tac) >>
      `k < LENGTH (h::fields)` by (fs[] >> numLib.ARITH_TAC) >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `k = LENGTH fields` >> gvs[oEL_def] >>
  `k < LENGTH fields` by numLib.ARITH_TAC >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.Reader.fits_fieldCtx  Read.lean:734 *)
Theorem IndSpec_Reader_fits_fieldCtx:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> IndSpec_NestFit L SS M phi
    ==> (!i f. oEL i fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH fields - 1 - i) f) ==> LENGTH ps =
    IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps
    ==>
  CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS fields) ==>
  (FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS fields) vs <=> IndSpec_FitsFields L SS M (MAP phi
    SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps fields vs) /\ (IndSpec_FitsFields L SS M (MAP
    phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps fields vs ==> (!k f. oEL (LENGTH fields - 1
    - k) fields = SOME f ==> k < LENGTH fields ==> IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier vs k) f))
Proof
rpt disch_tac >>
  `SetLib L` by metis_tac[read4_SetLib] >>
  qpat_x_assum `CtxWD _ _ _ _ _` mp_tac >>
  qpat_x_assum `!i f. _ ==> IndSpec_fieldScoped _ _ _ _` mp_tac >>
  qid_spec_tac `vs` >> Induct_on `fields`
  >- (Cases_on `vs` >> simp[IndSpec_fieldCtx_def, FitsVals_def, IndSpec_FitsFields_def]) >>
  qx_gen_tac `h` >> Cases_on `vs`
  >- simp[IndSpec_fieldCtx_def, FitsVals_def, IndSpec_FitsFields_def] >>
  rename1 `FitsVals L M' phi' _ _ (v::vs)` >>
  disch_then (strip_assume_tac o MATCH_MP read4_scope_tail) >>
  simp[IndSpec_fieldCtx_def, CtxWD_def] >> strip_tac >>
  qpat_x_assum `!vs. _ ==> _ ==> _` (qspec_then `vs` mp_tac) >>
  simp[] >> strip_tac >>
  `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps fields vs ==>
   IndSpec_IdxFitAt L SS M phi ps vs h /\
   interp L M' phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS (LENGTH fields) h) =
   IndSpec_fieldSet L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps vs h` by
    (strip_tac >>
     `LENGTH vs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
     `FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS fields) vs` by metis_tac[] >>
     irule (Q.INST [`env` |-> `env`] IndSpec_Reader_fieldDom_wd) >>
     simp[] >> metis_tac[]) >>
  simp[FitsVals_def, IndSpec_FitsFields_def] >> conj_tac
  >- metis_tac[] >>
  strip_tac >>
  `LENGTH vs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  drule (Q.ISPECL [`vs : 'a list`, `fields : Field list`, `h : Field`, `v : 'a`,
                    `IndSpec_IdxFitAt L SS M phi ps`] read4_idx_split) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.Reader.fits_fieldCtx_of_idx  Read.lean:799 *)
Theorem IndSpec_Reader_fits_fieldCtx_of_idx:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> (!i f. oEL i fields = SOME f
    ==> IndSpec_fieldScoped SS env (LENGTH fields - 1 - i) f) ==> LENGTH ps = IndSpec_nP SS ==> FitsVals L M
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> IndSpec_FitsFields L SS M
    (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps fields vs ==> (!k f. oEL (LENGTH
    fields - 1 - k) fields = SOME f ==> k < LENGTH fields ==> IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier vs k)
    f) ==> FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS fields) vs
Proof
rpt disch_tac >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  qpat_x_assum `!i f. _ ==> IndSpec_fieldScoped _ _ _ _` mp_tac >>
  qid_spec_tac `vs` >> Induct_on `fields`
  >- (Cases_on `vs` >> simp[IndSpec_fieldCtx_def, FitsVals_def, IndSpec_FitsFields_def]) >>
  qx_gen_tac `h` >> Cases_on `vs`
  >- simp[IndSpec_FitsFields_def] >>
  rename1 `FitsVals L M' phi' _ _ (v::vs)` >>
  disch_then (mp_tac o MATCH_MP read4_scope_tail) >> strip_tac >>
  simp[IndSpec_fieldCtx_def, FitsVals_def, IndSpec_FitsFields_def] >>
  strip_tac >> disch_tac >>
  `LENGTH vs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  mp_tac (Q.ISPECL [`vs : 'a list`, `fields : Field list`, `h : Field`, `v : 'a`,
                    `IndSpec_IdxFitAt L SS M phi ps`] read4_idx_split) >>
  simp[] >> strip_tac >>
  `interp L M' phi' (consList vs (consList ps rho)) (IndSpec_fieldDom SS (LENGTH fields) h) =
   IndSpec_fieldSet L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps vs h` by
    (irule IndSpec_Reader_fieldDom_fit >> simp[] >> metis_tac[]) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.minorsFrom  Read.lean:839 *)
Definition IndSpec_minorsFrom_def:
  (IndSpec_minorsFrom SS [] j = []) /\
  (IndSpec_minorsFrom SS (c :: cs) j = IndSpec_minorsFrom SS cs (j + 1) ++ [IndSpec_minorTy SS c j])
End

(* Lean: Fragment.IndSpec.minorsFrom_eq  Read.lean:845 *)
Theorem IndSpec_minorsFrom_eq:
  REVERSE (MAP (\i. IndSpec_minorTy SS (List_getD cs i <|name := ""; fields := []; idx := []|>) (j + i))
    (COUNT_LIST (LENGTH cs))) = IndSpec_minorsFrom SS cs j
Proof
rewrite_tac [COUNT_LIST_GENLIST, MAP_GENLIST] >>
  simp[I_THM, o_DEF] >> qid_spec_tac `j` >> Induct_on `cs`
  >- simp[GENLIST, IndSpec_minorsFrom_def] >>
  rpt gen_tac >> first_x_assum (qspec_then `j + 1` mp_tac) >>
  simp[GENLIST_CONS, IndSpec_minorsFrom_def, List_getD_def, Option_getD_def,
       oEL_def, o_DEF, ADD_CLAUSES] >>
  PURE_REWRITE_TAC [numLib.DECIDE ``!a b:num. SUC (a + b) = b + (a + 1)``] >>
  simp[]
QED

(* Lean: Fragment.IndSpec.minorsCtx_eq  Read.lean:859 *)
Theorem IndSpec_minorsCtx_eq:
  IndSpec_minorsCtx SS = IndSpec_minorsFrom SS SS.toIndBase.ctors 0
Proof
simp[IndSpec_minorsCtx_def, IndSpec_n_def] >>
  mp_tac (Q.INST [`j` |-> `0`, `cs` |-> `SS.toIndBase.ctors`] IndSpec_minorsFrom_eq) >> simp[]
QED

(* Lean: Fragment.IndSpec.ihCtxAux  Read.lean:863 *)
Definition IndSpec_ihCtxAux_def:
  (IndSpec_ihCtxAux nF oo [] l = []) /\
  (IndSpec_ihCtxAux nF oo (kf :: rest) l = IndSpec_ihCtxAux nF oo rest (l + 1) ++ [IndSpec_ihTy nF (FST kf) l oo
    (SND kf)])
End

(* Lean: Fragment.IndSpec.ihCtxAux_eq  Read.lean:870 *)
Theorem IndSpec_ihCtxAux_eq:
  REVERSE (MAPi (\i kf. IndSpec_ihTy nF (FST kf) (l + i) oo (SND kf)) ll) = IndSpec_ihCtxAux nF oo ll l
Proof
qid_spec_tac `l` >> Induct_on `ll`
  >- simp[IndSpec_ihCtxAux_def] >>
  rpt gen_tac >> first_x_assum (qspec_then `l + 1` mp_tac) >>
  simp[IndSpec_ihCtxAux_def, indexedListsTheory.MAPi_def, o_DEF, ADD_CLAUSES] >>
  PURE_REWRITE_TAC [numLib.DECIDE ``!a b:num. SUC (a + b) = b + (a + 1)``] >>
  simp[]
QED

(* Lean: Fragment.IndSpec.ihCtx_eq  Read.lean:882 *)
Theorem IndSpec_ihCtx_eq:
  IndSpec_ihCtx c j = IndSpec_ihCtxAux (LENGTH c.fields) (j + 1) (CtorSpec_recFields c) 0
Proof
simp[IndSpec_ihCtx_def] >>
  mp_tac (Q.INST [`l` |-> `0`, `nF` |-> `LENGTH c.fields`, `oo` |-> `j + 1`,
                  `ll` |-> `CtorSpec_recFields c`] IndSpec_ihCtxAux_eq) >> simp[]
QED

(* Lean: Fragment.IndSpec.fieldCtx_getElem?  Read.lean:887 *)
Theorem IndSpec_fieldCtx_getElemQ:
  oEL i (IndSpec_fieldCtx SS fields) = OPTION_MAP (\f. IndSpec_fieldDom SS (LENGTH fields - 1 - i) f) (oEL i
    fields)
Proof
qid_spec_tac `i` >> Induct_on `fields`
  >- simp[oEL_def, IndSpec_fieldCtx_def] >>
  gen_tac >> Cases >> simp[oEL_def, IndSpec_fieldCtx_def] >>
  `LENGTH fields - SUC n = LENGTH fields - 1 - n` by numLib.ARITH_TAC >>
  simp[]
QED

(* Lean: Fragment.IndSpec.consList_getD  Read.lean:897 *)
Theorem IndSpec_consList_getD:
  IndLib L ==> i < LENGTH vs ==> consList vs rho i = List_getD vs i L.pt
Proof
simp[consList_lt, List_getD_def, Option_getD_def, oEL_THM]
QED

(* Lean: Fragment.IndSpec.Reader₂  Read.lean:925 *)
Definition IndSpec_Reader2_def:
  IndSpec_Reader2 L env SS M phi M' phi' <=>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' /\
  (!j c. oEL j SS.toIndBase.ctors = SOME c ==> !ls'. M' c.name ls' = IndSpec_ctorSet L SS M ls' j c)
End

(* Lean: Fragment.IndSpec.reader₁F  Read.lean:934 *)
Theorem IndSpec_reader1F:
  IndLib L ==> (!ps isv. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params
    ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
    IndSpec_adm L SS (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps isv) = FF (MAP phi
    SS.toIndBase.lparams) ps isv) ==> Env_findQ env SS.toIndBase.name = NONE ==> IndSpec_Reader L SS env M phi FF
    (IndSpec_M1F L SS M FF) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
Proof
rw[IndSpec_Reader_def, AgreeOn_def, IndSpec_M1F_def] >>
  metis_tac[IndSpec_psi_map_agree, optionTheory.IS_SOME_DEF]
QED

(* Lean: Fragment.IndSpec.reader₁A  Read.lean:949 *)
Theorem IndSpec_reader1A:
  IndLib L ==> (!ps isv. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params
    ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
    IndSpec_adm L SS (MAP phi SS.toIndBase.lparams) ((IndSpec_Fam L SS M) (MAP phi SS.toIndBase.lparams) ps isv) =
    (IndSpec_Fam L SS M) (MAP phi SS.toIndBase.lparams) ps isv) ==> Env_findQ env SS.toIndBase.name = NONE ==>
    IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams))
Proof
simp[IndSpec_M1_def, IndSpec_reader1F]
QED

(* Lean: Fragment.IndSpec.reader₁  Read.lean:959 *)
Theorem IndSpec_reader1:
  IndLib L ==> SS.nest = NONE ==> Env_findQ env SS.toIndBase.name = NONE ==> IndSpec_NoRecDep SS ==> IndSpec_Reader
    L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
Proof
rpt strip_tac >> irule IndSpec_reader1A >>
  simp[IndSpec_adm_Fam_of, IndSpec_contOk_of_plain]
QED

(* Lean: Fragment.IndSpec.consList_three  Read.lean:966 *)
Theorem IndSpec_consList_three:
  consList a (consList b (consList c rho)) = consList (a ++ b ++ c) rho
Proof
simp[consList_append]
QED

(* Lean: Fragment.IndSpec.Reader.read_famVars  Read.lean:971 *)
Theorem IndSpec_Reader_read_famVars:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH os = oo ==> LENGTH ps
    = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params
    ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
  interp L M' phi' (consList isv (consList os (consList ps rho))) (IndSpec_famVars SS oo) = FF (MAP phi
    SS.toIndBase.lparams) ps isv
Proof
rpt strip_tac >>
  `SetLib L` by metis_tac[read4_SetLib] >>
  `LENGTH isv = IndSpec_nI SS` by
    (simp[IndSpec_nI_def] >> metis_tac[FitsVals_length]) >>
  simp[IndSpec_famVars_def] >>
  irule IndSpec_Reader_famAt_fit >>
  simp[interp_varsAt, shiftE_zero_zero, readEnv_consList] >>
  conj_tac
  >- (`LENGTH (isv ++ os) = oo + IndSpec_nI SS` by (simp[] >> numLib.ARITH_TAC) >>
      `shiftE (oo + IndSpec_nI SS) 0 (consList isv (consList os (consList ps rho))) = consList ps rho` by
        (mp_tac (Q.ISPECL [`isv ++ os`, `consList ps rho`] shiftE_consList) >>
         simp[consList_append]) >>
      simp[readEnv_consList]) >>
  qexistsl_tac [`M`, `env`] >> simp[]
QED

(* Lean: Fragment.IndSpec.Reader.read_motiveTy  Read.lean:986 *)
Theorem IndSpec_Reader_read_motiveTy:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS) = piCtx L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
    (\rho'. SetLib_piV L (FF (MAP phi SS.toIndBase.lparams) ps (readEnv (IndSpec_nI SS) rho')) (\x. SetLib_typeU L
      (Level_eval phi' (IndSpec_ell SS))))
Proof
rpt strip_tac >>
  `SetLib L` by metis_tac[read4_SetLib] >>
  simp[IndSpec_motiveTy_def, interp_mkPis, piCtx_cons, interp_def] >>
  irule piCtx_congr2 >> simp[] >> conj_tac
  >- (qx_gen_tac `vs` >> strip_tac >>
      `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices vs` by
        metis_tac[IndSpec_Reader_fits_indices] >>
      `LENGTH vs = IndSpec_nI SS` by
        (simp[IndSpec_nI_def] >> metis_tac[FitsVals_length]) >>
      `interp L M' phi' (consList vs (consList ps rho)) (IndSpec_famVars SS 0) =
       FF (MAP phi SS.toIndBase.lparams) ps vs` by
        (mp_tac (Q.INST [`oo` |-> `0`, `os` |-> `[]`, `isv` |-> `vs`] IndSpec_Reader_read_famVars) >>
         simp[consList_def] >> metis_tac[]) >>
      simp[readEnv_consList]) >>
  metis_tac[IndSpec_Reader_agree_indices]
QED
