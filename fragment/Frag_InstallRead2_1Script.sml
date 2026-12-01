Theory Frag_InstallRead2_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6
  Frag_Read_7

(* Lean: Fragment.readEnv_consList_take  InstallRead2.lean:27 *)
Theorem readEnv_consList_take:
  n <= LENGTH vs ==> !rho. readEnv n (consList vs rho) = TAKE n vs
Proof
  strip_tac >> gen_tac >>
  ‘consList vs rho = consList (TAKE n vs) (consList (DROP n vs) rho)’ by
    simp[GSYM consList_append] >>
  pop_assum (fn th => once_rewrite_tac [th]) >> simp[readEnv_consList]
QED

(* Lean: Fragment.readEnv_shiftE_consList  InstallRead2.lean:35 *)
Theorem readEnv_shiftE_consList:
  k + n <= LENGTH vs ==>
  !rho. readEnv n (shiftE k 0 (consList vs rho)) = TAKE n (DROP k vs)
Proof
  strip_tac >> gen_tac >>
  ‘k <= LENGTH vs /\ n <= LENGTH (DROP k vs)’ by
    (simp[] >> decide_tac) >>
  ‘consList vs rho = consList (TAKE k vs) (consList (DROP k vs) rho)’ by
    simp[GSYM consList_append] >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  ‘shiftE k 0 (consList (TAKE k vs) (consList (DROP k vs) rho)) =
    consList (DROP k vs) rho’ by
    (mp_tac (Q.SPECL [‘TAKE k vs’, ‘consList (DROP k vs) rho’] shiftE_consList) >> simp[]) >>
  simp[readEnv_consList_take]
QED

(* Lean: Fragment.IndSpec.Reader.u₀_eq  InstallRead2.lean:47 *)
Theorem IndSpec_Reader_u0_eq:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  Level_paramsIn SS.toIndBase.lparams SS.toIndBase.sort ==>
  IndSpec_u0 SS (MAP phi SS.toIndBase.lparams) = Level_eval phi' SS.toIndBase.sort
Proof
  rpt strip_tac >> simp[IndSpec_u0_def] >>
  irule Level_eval_congr >> qexists_tac ‘SS.toIndBase.lparams’ >>
  metis_tac[IndSpec_Reader_val_psi]
QED

(* Lean: Fragment.IndSpec.Reader.app_famSetF  InstallRead2.lean:54 *)
Theorem IndSpec_Reader_app_famSetF:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  LENGTH vs = IndSpec_nP SS + IndSpec_nI SS ==>
  TeleFitV L M' phi' rho (IndSpec_indType SS) vs ==>
  ?ps isv.
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv /\
    appList L (IndSpec_famSetF L SS M (MAP phi SS.toIndBase.lparams) FF) vs =
      FF (MAP phi SS.toIndBase.lparams) ps isv
Proof
  rpt strip_tac >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  ‘LENGTH vs = LENGTH (SS.toIndBase.indices ++ SS.toIndBase.params)’ by
    fs[IndSpec_nP_def, IndSpec_nI_def, ADD_COMM] >>
  ‘FitsVals L M' phi' rho (SS.toIndBase.indices ++ SS.toIndBase.params) (REVERSE vs)’ by
    fs[IndSpec_indType_def, TeleFitV_mkPis] >>
  qabbrev_tac ‘isv = TAKE (IndSpec_nI SS) (REVERSE vs)’ >>
  qabbrev_tac ‘ps = DROP (IndSpec_nI SS) (REVERSE vs)’ >>
  ‘isv ++ ps = REVERSE vs’ by simp[Abbr‘isv’, Abbr‘ps’] >>
  ‘LENGTH isv = IndSpec_nI SS’ by (simp[Abbr‘isv’, LENGTH_TAKE_EQ, LENGTH_REVERSE, IndSpec_nI_def] >> decide_tac) >>
  ‘LENGTH isv = LENGTH SS.toIndBase.indices’ by fs[IndSpec_nI_def] >>
  ‘FitsVals L M' phi' rho SS.toIndBase.params ps /\
   FitsVals L M' phi' (consList ps rho) SS.toIndBase.indices isv’ by
    (qpat_x_assum ‘FitsVals L M' phi' rho (_ ++ _) (REVERSE vs)’ mp_tac >>
     qpat_x_assum ‘isv ++ ps = REVERSE vs’ (fn th => once_rewrite_tac [GSYM th]) >>
     simp[FitsVals_append]) >>
  ‘LENGTH ps = IndSpec_nP SS’ by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  ‘!r. FitsVals L M' phi' r SS.toIndBase.params ps <=>
       FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps’ by
    metis_tac[IndSpec_Reader_fits_params] >>
  ‘!r. FitsVals L M' phi' (consList ps r) SS.toIndBase.indices isv <=>
       FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv’ by
    metis_tac[IndSpec_Reader_fits_indices] >>
  qexistsl_tac [‘ps’, ‘isv’] >> conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
  ‘FitsVals L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params) (isv ++ ps)’ by
    metis_tac[FitsVals_append] >>
  ‘vs = REVERSE (isv ++ ps)’ by metis_tac[REVERSE_REVERSE] >>
  ‘shiftE (IndSpec_nI SS) 0 (consList isv (consList ps (base L))) = consList ps (base L)’ by
    metis_tac[shiftE_consList] >>
  drule_all IndSpec_Reader_famSet_eq >> disch_then (fn th => rewrite_tac [th]) >>
  qpat_x_assum ‘isv ++ ps = REVERSE vs’ (K ALL_TAC) >>
  qpat_x_assum ‘vs = REVERSE (isv ++ ps)’ (fn th => once_rewrite_tac [th]) >>
  simp[appList_lamCtx, consList_append, readEnv_consList]
QED

(* Lean: Fragment.IndSpec.Reader.fib_app  InstallRead2.lean:84 *)
Theorem IndSpec_Reader_fib_app:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  (!ps isv.
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
    L.Mem (FF (MAP phi SS.toIndBase.lparams) ps isv) (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))) ==>
  LENGTH vs = IndSpec_nP SS + IndSpec_nI SS ==>
  TeleFitV L M' phi' rho (IndSpec_indType SS) vs ==>
  SetLib_Fib L (IndSpec_z SS (MAP phi SS.toIndBase.lparams))
    (appList L (IndSpec_famSetF L SS M (MAP phi SS.toIndBase.lparams) FF) vs)
Proof
  rpt strip_tac >>
  drule_all IndSpec_Reader_app_famSetF >>
  disch_then (qx_choosel_then [‘ps’, ‘isv’] strip_assume_tac) >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  simp[SetLib_Fib_def] >> IF_CASES_TAC
  >- metis_tac[IndSpec_z_iff, SetLib_mem_typeU_zero] >>
  metis_tac[IndSpec_Reader_admAt, IndSpec_strict_adm]
QED

(* Lean: Fragment.IndSpec.Reader.agree_base  InstallRead2.lean:107 *)
Theorem IndSpec_Reader_agree_base:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  (!i AA. oEL i Gamma = SOME AA ==>
    Expr_Scoped env SS.toIndBase.lparams (k + (LENGTH Gamma - 1 - i)) AA) ==>
  LENGTH vs = k ==>
  !rho rho'. CtxAgree L M' M' phi' phi' (consList vs rho) (consList vs rho') Gamma
Proof
  rpt strip_tac >> simp[CtxAgree_def] >> rpt gen_tac >> disch_tac >> qx_gen_tac ‘ws’ >> disch_tac >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  ‘LENGTH ws = LENGTH Gamma - (i + 1)’ by metis_tac[FitsVals_length, LENGTH_DROP] >>
  ‘Expr_Scoped env SS.toIndBase.lparams (k + (LENGTH Gamma - 1 - i)) AA’ by metis_tac[] >>
  ‘AgreeOn env M' M'’ by simp[AgreeOn_def] >>
  ‘!j. j < k + (LENGTH Gamma - 1 - i) ==>
    consList ws (consList vs rho) j = consList ws (consList vs rho') j’ by
    (simp[GSYM consList_append] >> rpt strip_tac >> irule consList_agree_lt >> simp[] >> decide_tac) >>
  metis_tac[interp_spec]
QED

(* Lean: Fragment.IndSpec.Reader.famSet_mem  InstallRead2.lean:121 *)
Theorem IndSpec_Reader_famSet_mem:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  (!ps isv.
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
    L.Mem (FF (MAP phi SS.toIndBase.lparams) ps isv) (SetLib_typeU L (IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)))) ==>
  !rho. L.Mem (IndSpec_famSetF L SS M (MAP phi SS.toIndBase.lparams) FF)
    (interp L M' phi' rho (IndSpec_indType SS))
Proof
  rpt strip_tac >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  ‘IndSpec_u0 SS (MAP phi SS.toIndBase.lparams) = Level_eval phi' SS.toIndBase.sort’ by
    metis_tac[IndSpec_Reader_u0_eq, IndSpec_Scoped_def] >>
  ‘!i AA. oEL i SS.toIndBase.params = SOME AA ==>
     Expr_Scoped env SS.toIndBase.lparams (LENGTH SS.toIndBase.params - 1 - i) AA’ by
     metis_tac[IndSpec_Scoped_def, IndSpec_nP_def] >>
  ‘CtxAgree L M' M' phi' phi' (base L) rho SS.toIndBase.params’ by
    (metis_tac[IndSpec_Reader_agree_base, CONJUNCT1 consList_def, CONJUNCT1 LENGTH, CONJUNCT1 ADD_CLAUSES]) >>
  ‘!ws. FitsVals L M' phi' (base L) SS.toIndBase.params ws ==>
    CtxAgree L M' M' phi' phi' (consList ws (base L)) (consList ws rho) SS.toIndBase.indices’ by
    (rpt strip_tac >>
     ‘LENGTH ws = IndSpec_nP SS’ by metis_tac[FitsVals_length, IndSpec_nP_def] >>
     ‘!i AA. oEL i SS.toIndBase.indices = SOME AA ==>
       Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + (LENGTH SS.toIndBase.indices - 1 - i)) AA’ by
       metis_tac[IndSpec_Scoped_def, IndSpec_nI_def] >>
     metis_tac[IndSpec_Reader_agree_base]) >>
  ‘CtxAgree L M' M' phi' phi' (base L) rho (SS.toIndBase.indices ++ SS.toIndBase.params)’ by
    metis_tac[CtxAgree_append] >>
  drule_all IndSpec_Reader_famSet_eq >> disch_then (fn th => rewrite_tac [th]) >>
  qabbrev_tac ‘G = (\r. FF (MAP phi SS.toIndBase.lparams)
    (readEnv (IndSpec_nP SS) (shiftE (IndSpec_nI SS) 0 r)) (readEnv (IndSpec_nI SS) r))’ >>
  ‘lamCtx L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params) G =
   lamCtx L M' phi' rho (SS.toIndBase.indices ++ SS.toIndBase.params) G’ by
    (irule lamCtx_congr2 >> simp[Abbr‘G’] >> rpt strip_tac >>
     ‘LENGTH vs = IndSpec_nP SS + IndSpec_nI SS’ by
       metis_tac[FitsVals_length, LENGTH_APPEND, IndSpec_nI_def, IndSpec_nP_def, ADD_COMM] >>
     simp[readEnv_shiftE_consList, readEnv_consList_take]) >>
  simp[IndSpec_indType_def, interp_mkPis] >>
  irule lamCtx_mem_piCtx >> simp[interp_sort, SetLib_IsTy_typeU] >> rpt strip_tac >>
  ‘LENGTH vs = IndSpec_nI SS + IndSpec_nP SS’ by
    metis_tac[FitsVals_length, LENGTH_APPEND, IndSpec_nI_def, IndSpec_nP_def] >>
  ‘IndSpec_nI SS <= LENGTH vs /\ IndSpec_nP SS <= LENGTH (DROP (IndSpec_nI SS) vs)’ by
    (simp[] >> decide_tac) >>
  ‘IndSpec_nP SS + IndSpec_nI SS <= LENGTH vs’ by decide_tac >>
  simp[Abbr‘G’, readEnv_shiftE_consList, readEnv_consList_take] >>
  qabbrev_tac ‘isv = TAKE (IndSpec_nI SS) vs’ >>
  qabbrev_tac ‘ps = DROP (IndSpec_nI SS) vs’ >>
  ‘isv ++ ps = vs’ by simp[Abbr‘isv’, Abbr‘ps’] >>
  ‘LENGTH isv = LENGTH SS.toIndBase.indices’ by simp[Abbr‘isv’, GSYM IndSpec_nI_def] >>
  ‘LENGTH ps = IndSpec_nP SS’ by (simp[Abbr‘ps’] >> decide_tac) >>
  ‘TAKE (IndSpec_nP SS) ps = ps’ by metis_tac[TAKE_LENGTH_ID] >>
  qpat_x_assum ‘Abbrev (ps = _)’ (fn th => once_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[] >>
  ‘FitsVals L M' phi' rho SS.toIndBase.params ps /\
   FitsVals L M' phi' (consList ps rho) SS.toIndBase.indices isv’ by
    metis_tac[FitsVals_append] >>
  metis_tac[IndSpec_Reader_fits_params, IndSpec_Reader_fits_indices]
QED

(* Lean: Fragment.IndSpec.Reader.agree_fieldCtx  InstallRead2.lean:165 *)
Theorem IndSpec_Reader_agree_fieldCtx:
  IndLib L ==> IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi FF M1 phi1 ==> IndSpec_Reader L SS env M phi FF M2 phi2 ==>
  LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  IndSpec_NestFit L SS M phi ==>
  (!i f. oEL i fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH fields - 1 - i) f) ==>
  CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS fields) ==>
  CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2) (IndSpec_fieldCtx SS fields)
Proof
  rpt (disch_tac ORELSE gen_tac) >>
  qpat_x_assum ‘CtxWD _ _ _ _ _’ mp_tac >>
  qpat_x_assum ‘!i f. oEL i fields = SOME f ==> _’ mp_tac >>
  qid_spec_tac ‘fields’ >> Induct >- simp[IndSpec_fieldCtx_def, CtxAgree_def, oEL_def] >>
  rw[IndSpec_fieldCtx_def, CtxWD_def] >>
  ‘!i f. oEL i fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH fields - 1 - i) f’ by
    (rpt strip_tac >> qpat_x_assum ‘!i f. oEL i (h::fields) = SOME f ==> _’ (qspecl_then [‘SUC i’, ‘f’] mp_tac) >>
     ‘LENGTH fields - SUC i = LENGTH fields - 1 - i’ by decide_tac >> simp[oEL_def]) >>
  ‘IndSpec_fieldScoped SS env (LENGTH fields) h’ by
    (qpat_x_assum ‘!i f. oEL i (h::fields) = SOME f ==> _’ (qspecl_then [‘0’, ‘h’] mp_tac) >> simp[oEL_def]) >>
  ‘CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2) (IndSpec_fieldCtx SS fields)’ by
    metis_tac[] >>
  irule CtxAgree_of_cons >> simp[] >> rpt strip_tac >>
  ‘FitsVals L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS fields) vs’ by metis_tac[FitsVals_congr2] >>
  ‘IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps)
     ps fields vs’ by metis_tac[IndSpec_Reader_fits_fieldCtx] >>
  ‘LENGTH vs = LENGTH fields’ by metis_tac[IndSpec_FitsFields_length] >>
  ‘WellDenoted L M2 phi2 (consList vs (consList ps rho2)) (IndSpec_fieldDom SS (LENGTH fields) h) /\
   SetLib_IsTy L (interp L M2 phi2 (consList vs (consList ps rho2)) (IndSpec_fieldDom SS (LENGTH fields) h))’ by
    metis_tac[] >>
  ‘IndSpec_IdxFitAt L SS M phi ps vs h /\
   interp L M2 phi2 (consList vs (consList ps rho2)) (IndSpec_fieldDom SS (LENGTH fields) h) =
   IndSpec_fieldSet L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps vs h’ by
    metis_tac[IndSpec_Reader_fieldDom_wd] >>
  metis_tac[IndSpec_Reader_fieldDom_fit]
QED

(* Lean: Fragment.IndSpec.Reader.idxFit_of_wd  InstallRead2.lean:193 *)
Theorem IndSpec_Reader_idxFit_of_wd:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  MEM c SS.toIndBase.ctors ==>
  WellDenoted L M' phi' rho (IndSpec_ctorType SS c) ==>
  SetLib_IsTy L (interp L M' phi' rho (IndSpec_ctorType SS c)) ==>
  IndSpec_NestFit L SS M phi ==>
  LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) /\
  (!fs.
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (FF (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs ==>
    FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs /\
    (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
      IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f) /\
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
      (IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  fs[IndSpec_ctorType_def] >>
  ‘!fs. FitsVals L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) fs ==>
    interp L M' phi' (consList fs rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx) <> L.pt’ by
    metis_tac[body_ne_pt_of_mkPis] >>
  fs[WellDenoted_mkPis] >>
  ‘FitsVals L M' phi' rho SS.toIndBase.params ps’ by metis_tac[IndSpec_Reader_fits_params] >>
  ‘CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields)’ by metis_tac[IndSpec_CtxWD_append'] >>
  ‘(!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) /\
   LENGTH c.idx = IndSpec_nI SS /\
   (!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e)’ by
    metis_tac[IndSpec_Scoped_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> gen_tac >> disch_tac >>
  drule_all (Q.INST [‘vs’ |-> ‘fs’, ‘fields’ |-> ‘c.fields’] IndSpec_Reader_fits_fieldCtx) >>
  disch_then strip_assume_tac >>
  ‘FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs’ by metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- (fs[SUB_RIGHT_SUB, ADD_COMM] >> metis_tac[]) >>
  ‘LENGTH fs = LENGTH c.fields’ by metis_tac[IndSpec_FitsFields_length] >>
  ‘FitsVals L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) (fs ++ ps)’ by
    simp[FitsVals_append, IndSpec_length_fieldCtx] >>
  ‘WellDenoted L M' phi' (consList fs (consList ps rho)) (IndSpec_famAt SS (LENGTH c.fields) c.idx) /\
   interp L M' phi' (consList fs (consList ps rho)) (IndSpec_famAt SS (LENGTH c.fields) c.idx) <> L.pt’ by
    metis_tac[consList_append] >>
  ‘shiftE (LENGTH c.fields) 0 (consList fs (consList ps rho)) = consList ps rho’ by
    metis_tac[shiftE_consList] >>
  ‘readEnv (IndSpec_nP SS) (shiftE (LENGTH c.fields) 0 (consList fs (consList ps rho))) = ps’ by
    simp[readEnv_consList] >>
  ‘IndSpec_nP SS + LENGTH c.fields <= LENGTH fs + LENGTH ps’ by decide_tac >>
  ‘REVERSE (MAP (interp L M' phi' (consList fs (consList ps rho))) c.idx) =
    IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx’ by
    metis_tac[IndSpec_Reader_idxVals_eq] >>
  metis_tac[IndSpec_Reader_famAt_wd]
QED
