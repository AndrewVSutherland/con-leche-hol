Theory Frag_InstallRead2_2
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
  Frag_Read_7 Frag_InstallRead2_1

(* Lean: Fragment.IndSpec.Reader₂.ctorSet_mem  InstallRead2.lean:228 *)
Theorem IndSpec_Reader2_ctorSet_mem:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader2 L env SS M phi M' phi' ==>
  Env_findQ env SS.toIndBase.name = NONE ==>
  oEL j SS.toIndBase.ctors = SOME c ==>
  WellDenoted L M' phi' rho (IndSpec_ctorType SS c) ==>
  SetLib_IsTy L (interp L M' phi' rho (IndSpec_ctorType SS c)) ==>
  IndSpec_NestFit L SS M phi ==> IndSpec_NoRecDep SS ==>
  (!ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_DomsBounded L SS M (MAP phi SS.toIndBase.lparams) ps) ==>
  (!ps. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_ContOk L SS M (MAP phi SS.toIndBase.lparams) ps) ==>
  L.Mem (IndSpec_ctorSet L SS M (MAP phi SS.toIndBase.lparams) j c)
    (interp L M' phi' rho (IndSpec_ctorType SS c))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `MEM c SS.toIndBase.ctors` by
    metis_tac[oEL_EQ_EL, MEM_EL] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi'` by
    fs[IndSpec_Reader2_def] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) (IndSpec_M1 L SS M)
     (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))` by
    (irule IndSpec_reader1A >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> irule IndSpec_Reader_admAt >>
     metis_tac[]) >>
  `(!i f. oEL i c.fields = SOME f ==>
       IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) /\
   LENGTH c.idx = IndSpec_nI SS /\
   (!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams
     (IndSpec_nP SS + LENGTH c.fields) e)` by
    (qpat_x_assum `IndSpec_Scoped SS env`
      (strip_assume_tac o REWRITE_RULE [IndSpec_Scoped_def]) >>
     first_x_assum (qspec_then `c` mp_tac) >> simp[]) >>
  `CtxWD L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) /\
   (!vs. FitsVals L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) vs ==>
     WellDenoted L M' phi' (consList vs rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx))` by
    (qpat_x_assum `WellDenoted _ _ _ _ _` mp_tac >>
     simp[IndSpec_ctorType_def, WellDenoted_mkPis]) >>
  `!vs. FitsVals L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) vs ==>
      interp L M' phi' (consList vs rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx) <> L.pt` by
    (gen_tac >> disch_tac >> irule body_ne_pt_of_mkPis >> fs[IndSpec_ctorType_def] >>
     qexists_tac `IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params` >> simp[]) >>
  `!ps. FitsVals L M' phi' rho SS.toIndBase.params ps ==>
       CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    metis_tac[IndSpec_CtxWD_append'] >>
  `!ps. FitsVals L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
                 (base L) SS.toIndBase.params ps <=>
         FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
                 (base L) SS.toIndBase.params ps` by
    (gen_tac >> irule IndSpec_Reader_fits_params >> metis_tac[]) >>
  `!ps. FitsVals L M' phi' rho SS.toIndBase.params ps <=>
         FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
                 (base L) SS.toIndBase.params ps` by
    (gen_tac >> irule IndSpec_Reader_fits_params >> metis_tac[]) >>
  `CtxAgree L (IndSpec_M1 L SS M) M' (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) phi'
            (base L) rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)` by
    (irule CtxAgree_append >> simp[] >> conj_tac
     >- (rpt strip_tac >>
         `LENGTH ws = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
         irule IndSpec_Reader_agree_fieldCtx >> simp[] >>
         qexistsl_tac [`IndSpec_Fam L SS M`, `M`, `env`, `phi`] >> fs[]) >>
     rw[CtxAgree_def] >>
         `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS - 1 - i) AA` by
           (qpat_x_assum `IndSpec_Scoped SS env`
             (strip_assume_tac o REWRITE_RULE [IndSpec_Scoped_def]) >>
            qpat_x_assum `!k A. oEL k SS.toIndBase.params = SOME A ==> _`
              (qspecl_then [`i`, `AA`] mp_tac) >> simp[]) >>
         `LENGTH vs = IndSpec_nP SS - 1 - i` by
           (drule_all FitsVals_length >> simp[IndSpec_nP_def, arithmeticTheory.ADD_COMM]) >>
         `!MM pp rr. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) MM pp ==>
            interp L MM pp (consList vs rr) AA =
            interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
              (consList vs (envP L [])) AA` by
           (rpt strip_tac >>
            irule (SIMP_RULE (srw_ss()) [consList_nil]
                     (Q.INST [`ps` |-> `[]`] IndSpec_Reader_read)) >> simp[] >>
            qexistsl_tac [`IndSpec_Fam L SS M`, `env`, `IndSpec_nP SS - 1 - i`] >> simp[]) >>
         pop_assum (fn h =>
           qspecl_then [`IndSpec_M1 L SS M`, `IndSpec_psi SS (MAP phi SS.toIndBase.lparams)`, `base L`] mp_tac h >>
           qspecl_then [`M'`, `phi'`, `rho`] mp_tac h) >> simp[]) >>
  `lamCtx L (IndSpec_M1 L SS M) (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
          (base L) (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)
          (\r. IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j (readEnv (LENGTH c.fields) r)) =
   lamCtx L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)
          (\r. IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j (readEnv (LENGTH c.fields) r))` by
    (irule lamCtx_congr2 >> simp[] >> rpt strip_tac >>
     `LENGTH vs = LENGTH c.fields + LENGTH SS.toIndBase.params` by
       metis_tac[FitsVals_length, LENGTH_APPEND, IndSpec_length_fieldCtx] >>
     simp[readEnv_consList_take]) >>
  simp[IndSpec_ctorType_def, IndSpec_ctorSet_def, interp_mkPis] >>
  `!vs. FitsVals L M' phi' rho (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params) vs ==>
     L.Mem (IndSpec_ctorVal L SS (MAP phi SS.toIndBase.lparams) j
               (readEnv (LENGTH c.fields) (consList vs rho)))
       (interp L M' phi' (consList vs rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx)) /\
     SetLib_IsTy L (interp L M' phi' (consList vs rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx))` suffices_by
    (strip_tac >> irule lamCtx_mem_piCtx >> simp[] >> metis_tac[]) >>
  gen_tac >> disch_tac >>
  `LENGTH vs = LENGTH c.fields + LENGTH SS.toIndBase.params` by
    metis_tac[FitsVals_length, LENGTH_APPEND, IndSpec_length_fieldCtx] >>
  `?fs ps. vs = fs ++ ps /\ LENGTH fs = LENGTH c.fields` by
    (qexistsl_tac [`TAKE (LENGTH c.fields) vs`, `DROP (LENGTH c.fields) vs`] >>
     simp[TAKE_DROP, LENGTH_TAKE_EQ]) >>
  qpat_x_assum `vs = _` SUBST_ALL_TAC >>
  `FitsVals L M' phi' rho SS.toIndBase.params ps /\
   FitsVals L M' phi' (consList ps rho) (IndSpec_fieldCtx SS c.fields) fs` by
    (qpat_x_assum `FitsVals L M' phi' rho (_ ++ _) _` mp_tac >>
     simp[FitsVals_append, IndSpec_length_fieldCtx]) >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps` by
    metis_tac[] >>
  `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
     (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs` by
    (mp_tac (Q.INST [`FF` |-> `IndSpec_Fam L SS M`, `fields` |-> `c.fields`,
                     `vs` |-> `fs`] IndSpec_Reader_fits_fieldCtx) >> fs[]) >>
  `readEnv (IndSpec_nP SS) (shiftE (LENGTH c.fields) 0 (consList (fs ++ ps) rho)) = ps` by
    simp[consList_append, shiftE_consList', readEnv_consList] >>
  `WellDenoted L M' phi' (consList (fs ++ ps) rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx)` by
    metis_tac[] >>
  `interp L M' phi' (consList (fs ++ ps) rho) (IndSpec_famAt SS (LENGTH c.fields) c.idx) <> L.pt` by
    metis_tac[] >>
  drule_all IndSpec_Reader_famAt_wd >> strip_tac >>
  `REVERSE (MAP (interp L M' phi' (consList fs (consList ps rho))) c.idx) =
     IndSpec_idxVals L SS M (MAP phi SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx` by
    (irule IndSpec_Reader_idxVals_eq >> simp[] >>
     qexistsl_tac [`IndSpec_Fam L SS M`, `env`, `IndSpec_nP SS + LENGTH c.fields`] >>
     simp[arithmeticTheory.ADD_COMM]) >>
  simp[consList_append, readEnv_consList] >> conj_tac
  >- (irule IndSpec_ctorVal_mem_Fam >> metis_tac[]) >>
  irule SetLib_IsTy_of_mem_typeU >> simp[] >>
  qexists_tac `IndSpec_u0 SS (MAP phi SS.toIndBase.lparams)` >>
  irule IndSpec_Fam_mem_typeU >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Reader.motiveOk_of_mem  InstallRead2.lean:301 *)
Theorem IndSpec_Reader_motiveOk_of_mem:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==>
  LENGTH ps = IndSpec_nP SS ==>
  FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  L.Mem m (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) ==>
  !isv. FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==>
    !t. L.Mem t (FF (MAP phi SS.toIndBase.lparams) ps isv) ==>
      L.Mem (appList L m (REVERSE isv ++ [t])) (SetLib_typeU L (Level_eval phi' (IndSpec_ell SS)))
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH isv = IndSpec_nI SS` by metis_tac[FitsVals_length, IndSpec_nI_def] >>
  drule_all IndSpec_Reader_read_motiveTy >> disch_then (fs o single) >>
  qpat_x_assum `L.Mem m (piCtx _ _ _ _ _ _)` (fn hm =>
    first_assum (fn hL =>
      let val th = MATCH_MP appList_mem_of_piCtx hL in
        mp_tac (MATCH_MP th hm)
      end)) >>
  disch_then (qspec_then `isv` mp_tac) >> simp[readEnv_consList] >> strip_tac >>
  simp[appList_append, appList_cons, appList_nil] >>
  qpat_x_assum `L.Mem (appList _ _ _) (SetLib_piV _ _ _)` (fn hm =>
    first_assum (fn hL =>
      let val th = MATCH_MP SetLib_app_mem_piV hL in
        mp_tac (MATCH_MP th hm)
      end)) >> disch_then (qspec_then `t` mp_tac) >> simp[]
QED
