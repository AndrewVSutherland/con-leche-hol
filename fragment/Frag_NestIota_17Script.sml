Theory Frag_NestIota_17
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
  Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14 Frag_NestIota_15 Frag_NestIota_16

(* Lean: Fragment.IndSpec.rule1_coreB  NestIota.lean:2564 *)
Theorem IndSpec_rule1_coreB:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_rec1Info SS N).lparams) ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> !ps mins minsK fs m' m1. (LENGTH ps = IndSpec_nP SS) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH fs = LENGTH (IndSpec_classCtor SS N
    c).fields) ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> L.Mem m' (interp L (IndSpec_M3N L SS M N)
    (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1
    (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps
    rho)) (IndSpec_motiveTy1 SS N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList [m1; m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
    FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;
    m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==> IndSpec_FitsFields L SS M (MAP (Level_substVal
    phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==>
    ((appList L (IndSpec_M3N L SS M N N.aux (MAP (Level_eval phi) us)) ((((REVERSE ps ++ [m'; m1]) ++ REVERSE
    mins) ++ REVERSE minsK) ++ [IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi
    (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs]) = appList L (interp L (IndSpec_M3N L SS M N)
    phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us (IndSpec_rule1Rhs SS N c j))) (REVERSE ((((fs ++
    minsK) ++ mins) ++ [m1; m']) ++ ps))) /\ (WellDenoted L (IndSpec_M3N L SS M N) phi rho (Expr_instL
    (IndSpec_rec1Info SS N).lparams us (IndSpec_rule1Rhs SS N c j)) /\ SpineOk L (interp L (IndSpec_M3N L SS M
    N) phi rho (Expr_instL (IndSpec_rec1Info SS N).lparams us (IndSpec_rule1Rhs SS N c j))) (REVERSE ((((fs ++
    minsK) ++ mins) ++ [m1; m']) ++ ps))))
Proof
  let
    val assumption = ASSUM_LIST (FIRST o map ACCEPT_TAC)
    val intro = rpt (gen_tac ORELSE disch_then strip_assume_tac)
    fun use_h th =
      if is_conj (concl th) then EVERY (map use_h (CONJUNCTS th))
      else assume_tac th
    fun semantic th = INST_TYPE (map (fn ty => ty |-> mk_vartype "'V") (type_vars_in_term (concl th))) th
    fun at th args (asl,w) =
      let
        fun go th args =
          let val th = BETA_RULE th in
          if is_imp (concl th) then
            let val p = fst (dest_imp (concl th))
                val hp = (TAC_PROOF ((asl,p), FIRST [assumption, (simp[] >> NO_TAC)])
                          handle e => (print ("Failed premise: " ^ term_to_string p ^ "\n"); raise e))
            in go (MP th hp) args end
          else case args of [] => th | a::rest => go (Q.SPEC a th) rest end
      in use_h (go th args) (asl,w) end
  in
  simp[IndSpec_rec1Info_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  MAP_EVERY Q.X_GEN_TAC [‘ps0’,‘mins0’,‘minsK0’,‘fs0’,‘mot0’,‘mot10’] >>
  intro >>
  ‘SetLib L’ by fs[IndLib_def,UnivLib_def] >>
  ‘IndSpec_Scoped SS env’ by metis_tac[IndSpec_OkN_scoped] >>
  ‘SS.nest = SOME N’ by metis_tac[IndSpec_OkN_nest] >>
  ‘MEM c N.K.ctors’ by (fs[oEL_THM] >> BasicProvers.EVERY_CASE_TAC >> fs[] >> metis_tac[EL_MEM]) >>
  ‘j < NestInfo_nK N’ by (fs[NestInfo_nK_def,oEL_THM] >> BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  at IndSpec_K_law [] >>
  at IndSpec_K_ctors_stored [‘env’,‘SS’,‘N’,‘M’] >>
  ‘IndSpec_Reader2 L env SS M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_M3N L SS M N) (Level_substVal
      phi (IndSpec_recLparams SS) us)’ by metis_tac[IndSpec_reader3N] >>
  ‘IndSpec_Reader L SS env M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_Fam L SS M) (IndSpec_M3N L SS M
      N) (Level_substVal phi (IndSpec_recLparams SS) us)’ by fs[IndSpec_Reader2_def] >>
  ‘IndSpec_NestFacts L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N’ by metis_tac[IndSpec_nestFacts] >>
  at IndSpec_nestFit [‘(Level_substVal phi (IndSpec_recLparams SS) us)’] >>
  ‘LENGTH N.lsK = LENGTH N.K.lparams /\ LENGTH N.args + 1 = NestInfo_nPK N’ by
    metis_tac[IndSpec_OkN_nestScoped,IndSpec_NestScoped_def] >>
  ‘!i f. oEL i (IndSpec_classCtor SS N c).fields = SOME f ==>
     IndSpec_fieldScoped SS env ((LENGTH (IndSpec_classCtor SS N c).fields) - 1 - i) f’ by metis_tac[IndSpec_classCtor_fieldScoped] >>
  ‘CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_rec1Ctx SS N)’ by
    (‘WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_rec1Type SS N)’ by metis_tac[IndSpec_wd_rec1Type] >>
     fs[IndSpec_rec1Type_eq] >> qpat_x_assum ‘WellDenoted L _ _ _ (Expr_mkPis _ _)’ mp_tac >> simp[WellDenoted_mkPis]) >>
  ‘!ps. FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho SS.toIndBase.params ps ==>
      CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
      (IndSpec_extrasN SS N)’ by
    metis_tac[IndSpec_wd_extrasN_of_rec1Ctx] >>
  ‘!ps. FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base
      L) SS.toIndBase.params ps <=> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
      rho SS.toIndBase.params ps’ by
    metis_tac[IndSpec_Reader_fits_params] >>
  ‘!ps. FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base
      L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP (Level_substVal phi
      (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps)’ by metis_tac[IndSpec_memberIdx_fits] >>
  ‘IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) N) = IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)’ by
    metis_tac[IndSpec_NestFacts_z_eq] >>
  ‘!ps fs. FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))
      (base L) SS.toIndBase.params ps ==> IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
      us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==> IndSpec_ClassFits L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N (IndSpec_Fam L SS M (MAP (Level_substVal
      phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP (Level_substVal phi
      (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps)) (\x. T) ps (IndSpec_classCtor SS N c).fields fs’ by
    (intro >>
     ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L
         ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
         SS.toIndBase.lparams) N ps)’ by metis_tac[] >>
     ‘IndSpec_adm L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M
         (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP
         (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps)) = (IndSpec_Fam L SS M (MAP
         (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP
         (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps))’ by metis_tac[IndSpec_fam_adm] >>
     at IndSpec_ClassFits_iff_FitsFields [‘SS’,‘N’,‘L’,‘M’,‘(MAP (Level_substVal phi (IndSpec_recLparams SS) us)
         SS.toIndBase.lparams)’,‘ps’,‘c.fields’,‘fs’] >>
     fs[IndSpec_classCtor_def]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) ==> LENGTH minsK = NestInfo_nK N ==>
      (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) ((LENGTH (IndSpec_classCtor SS N
      c).fields) + NestInfo_nK N - 1 - j) = IndSpec_minorKAt L N minsK j’ by
    (intro >>
     ‘(LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j = (NestInfo_nK N - 1 - j) + LENGTH fs’ by decide_tac >>
     ‘NestInfo_nK N - 1 - j < LENGTH minsK’ by decide_tac >>
     qpat_x_assum ‘(LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j = _’ SUBST1_TAC >>
     PURE_REWRITE_TAC[consList_ge,consList_append] >> simp[IndSpec_consList_getD,IndSpec_minorKAt_def]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) ==> LENGTH minsK = NestInfo_nK N ==>
      interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK
      ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N c).fields) +
      NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN
      SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N
      c)))) = appList L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ (MAP (\kf. interp L (IndSpec_M3N L SS M N)
      (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps
      rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
      (IndSpec_classCtor SS N c))))’ by
    (intro >> simp[interp_mkAppN_appList,interp_bvar,MAP_APPEND,MAP_MAP_o,combinTheory.o_DEF,
                           interp_varsAt,shiftE_zero_zero,readEnv_consList] >> metis_tac[]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
      phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> IndSpec_FitsFields L
      SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields
      fs ==>
      interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK
      ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_const c.name N.lsK) (IndSpec_classArgs SS N ((LENGTH
      (IndSpec_classCtor SS N c).fields) + IndSpec_oN SS N) ++ Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N
      c).fields))) = (IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams
      SS) us) SS.toIndBase.lparams) N) j fs)’ by
    (intro >>
     ‘LENGTH ((minsK ++ mins) ++ [m1;m']) = IndSpec_oN SS N’ by
       (fs[IndSpec_oN_def] >> decide_tac) >>
     ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L
         ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
         SS.toIndBase.lparams) N ps)’ by metis_tac[] >>
     Cases_on ‘IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’ >-
       (‘IS_SOME (Env_findQ env c.name)’ by metis_tac[] >>
        at IndSpec_Reader_classCtorApp_read
           [‘env’,‘SS’,‘N’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal
               phi (IndSpec_recLparams SS) us)’,‘c’,‘IndSpec_oN
               SS N’,‘0’,‘[]’,‘fs’,‘(minsK
               ++ mins) ++ [m1;m']’,‘ps’,‘rho’] >>
        qpat_x_assum ‘!j c. oEL j N.K.ctors = SOME c ==> !ls. M c.name ls = _’ (mp_tac o Q.SPECL [‘j’,‘c’]) >>
        strip_tac >> fs[consList_def,IndSpec_ctorVal_def,IndSpec_KS_ctorSet_eq_pt,appList_pt]) >>
     ‘IndSpec_ClassFits L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N
         (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps
         (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps))
         (\x. T) ps (IndSpec_classCtor SS N c).fields fs’ by metis_tac[] >>
     at IndSpec_Reader_classCtorApp_eq
       [‘SS’,‘N’,‘L’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘env’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal
           phi (IndSpec_recLparams SS) us)’,‘j’,‘c’,‘IndSpec_oN
           SS N’,‘0’,‘[]’,‘fs’,‘(minsK
           ++ mins) ++ [m1;m']’,‘ps’,‘rho’] >>
     fs[consList_def,IndSpec_ctorVal_def,IndSpec_KS_tagOf]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
      phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> IndSpec_FitsFields L
      SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields
      fs ==>
      interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK
      ++ mins) ++ [m1;m']) (consList ps rho))) (IndSpec_rule1BodyTy SS N c) = appList L m1 [(IndSpec_ctorVal L
      (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j
      fs)]’ by
    (intro >>
     ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK
         ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_const c.name N.lsK) (IndSpec_classArgs SS N
         ((LENGTH (IndSpec_classCtor SS N c).fields) + IndSpec_oN SS N) ++ Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS
         N c).fields))) = (IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi
         (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs)’ by metis_tac[] >>
     ‘(LENGTH (IndSpec_classCtor SS N c).fields) + IndSpec_oN SS N - 2 = (IndSpec_oN SS N - 2) + LENGTH fs’ by
       (fs[IndSpec_oN_def] >> decide_tac) >>
     ‘IndSpec_oN SS N - 2 = LENGTH (minsK ++ mins)’ by (fs[IndSpec_oN_def] >> decide_tac) >>
     ‘(consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) ((LENGTH (IndSpec_classCtor SS N
         c).fields) + IndSpec_oN SS N - 2) = m1’ by
       (qpat_x_assum ‘(LENGTH (IndSpec_classCtor SS N c).fields) + IndSpec_oN SS N - 2 = _’ SUBST1_TAC >>
        PURE_REWRITE_TAC[consList_ge] >>
        qpat_x_assum ‘IndSpec_oN SS N - 2 = _’ SUBST1_TAC >>
        PURE_REWRITE_TAC[consList_append_cons_self] >> REFL_TAC) >>
     PURE_REWRITE_TAC[IndSpec_rule1BodyTy_def,LET_THM] >> BETA_TAC >>
     PURE_ONCE_REWRITE_TAC[MATCH_MP (SPEC_ALL interp_mkAppN_appList) (ASSUME “SetLib (L:'V lib)”)] >>
     PURE_REWRITE_TAC[MAP,MATCH_MP (SPEC_ALL interp_bvar)
       (ASSUME “SetLib (L:'V lib)”)] >>
     qpat_x_assum ‘(consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) ((LENGTH (IndSpec_classCtor
         SS N c).fields) + IndSpec_oN SS N - 2) = m1’ SUBST1_TAC >> simp[]) >>
  ‘!minsK mins m1 m' ps. (LENGTH mins = IndSpec_n SS /\ LENGTH minsK = NestInfo_nK N) ==>
      FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base
      L) SS.toIndBase.params ps ==> L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
      SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal
      phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==> FitsVals L
      (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1;m'] (consList ps rho))
      (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS)
      us) (consList (mins ++ [m1;m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==>
      !c'. MEM c' N.K.ctors ==> CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
      (consList ps rho)
       (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c').fields)’ by
    (intro >>
     ‘CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
         (IndSpec_extrasN SS N)’ by metis_tac[] >>
     ‘?i. oEL i N.K.ctors = SOME c'’ by metis_tac[MEM_EL,oEL_THM] >>
     at IndSpec_wdFieldCtxK [‘SS’,‘N’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘ps’,‘m1’,‘m'’,‘mins’,‘minsK’,‘rho’,‘i’,‘c'’] >>
     assumption) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
      phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> L.Mem m' (interp L
      (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS))
      ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList
      ps rho)) (IndSpec_motiveTy1 SS N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
      SS) us) (consList [m1;m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N)
      (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;m']) (consList ps rho))
      (IndSpec_minorsCtxK SS N) minsK ==> IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
      us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==>
      !ihs. ListRel (IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> fs) (CtorSpec_recFields
      (IndSpec_classCtor SS N c)) ihs ==>
      L.Mem (appList L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ ihs)) (appList L m1 [(IndSpec_ctorVal L
      (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j
      fs)]) /\
     SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ ihs)’ by
    (intro >>
     ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L
         ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
         SS.toIndBase.lparams) N ps)’ by metis_tac[] >>
     ‘CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
         (IndSpec_extrasN SS N)’ by metis_tac[] >>
     qpat_assum ‘!minsK mins m1 m' ps. _ ==> _ ==> _ ==> _ ==> _ ==> _ ==> !c'. MEM c' N.K.ctors ==> _’
       (fn th => at th [‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’]) >>
     at IndSpec_wd_minors_of_extrasN [‘SS’,‘N’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘ps’,‘m1’,‘m'’,‘mins’,‘rho’] >>
     Cases_on ‘IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’ >-
       (at IndSpec_Reader2_minorOkK_of_fits_prop
          [‘env’,‘SS’,‘N’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal
              phi (IndSpec_recLparams SS) us)’,‘ps’,‘rho’,‘m1’,‘m'’,‘mins’,‘minsK’,‘j’,‘c’,‘fs’,‘ihs’] >>
        fs[IndSpec_ctorVal_def]) >>
     ‘IndSpec_ClassFits L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N
         (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps
         (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps))
         (\x. T) ps (IndSpec_classCtor SS N c).fields fs’ by metis_tac[] >>
     at IndSpec_Reader2_minorOkK_of_fits
       [‘SS’,‘N’,‘L’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘env’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal
           phi (IndSpec_recLparams SS) us)’,‘ps’,‘rho’,‘m1’,‘m'’,‘mins’,‘minsK’,‘j’,‘c’,‘fs’,‘ihs’] >>
     fs[IndSpec_ctorVal_def,IndSpec_KS_tagOf]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP (Level_substVal
      phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> L.Mem m' (interp L
      (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS))
      ==> L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList
      ps rho)) (IndSpec_motiveTy1 SS N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
      SS) us) (consList [m1;m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N)
      (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;m']) (consList ps rho))
      (IndSpec_minorsCtxK SS N) minsK ==> IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
      us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==>
     !kf. MEM kf (CtorSpec_recFields (IndSpec_classCtor SS N c)) ==>
      WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList
      ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields)
      (FST kf) (SND kf)) /\ (IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> fs) kf (interp L (IndSpec_M3N L
      SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1;m'])
      (consList ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) /\
      (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==> interp L (IndSpec_M3N L SS M N)
      (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps
      rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf)) = IndSpec_ihSemN L SS
      M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins :=
      mins; minsK := minsK |> fs kf)’ by
    (intro >>
     qpat_assum ‘!minsK mins m1 m' ps. _ ==> _ ==> _ ==> _ ==> _ ==> _ ==> !c'. MEM c' N.K.ctors ==> _’
       (fn th => at th [‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’,‘c’]) >>
     at IndSpec_ihValN_ok [‘env’,‘SS’,‘N’,‘M’,‘phi’,‘rho’,‘us’,‘(IndSpec_classCtor SS N c)’,‘kf’,‘fs’,‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’] >>
     simp[]) >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==>
      (FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N
      (IndSpec_classCtor SS N c)) ((((fs ++ minsK) ++ mins) ++ [m1;m']) ++ ps) <=> FitsVals L M (IndSpec_psi SS (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps /\ L.Mem
      m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
      (IndSpec_motiveTy SS)) /\ L.Mem m1 (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS)
      us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\ FitsVals L (IndSpec_M3N L SS M N) (Level_substVal
      phi (IndSpec_recLparams SS) us) (consList [m1;m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins /\ FitsVals L
      (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1;m']) (consList ps
      rho)) (IndSpec_minorsCtxK SS N) minsK /\ IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams
      SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs)’ by
    (rpt gen_tac >> disch_then strip_assume_tac >>
     at IndSpec_fits_ruleCtxK [‘env’,‘SS’,‘N’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘rho’,‘j’,‘c’,‘fs’,‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’] >> assumption) >>
  ‘WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis
      (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (IndSpec_rule1BodyTy SS N c))’ by
    metis_tac[IndSpec_wd_rule1Type,IndSpec_rule1Type_def] >>
  ‘!fs minsK mins m1 m' ps. LENGTH fs = (LENGTH (IndSpec_classCtor SS N c).fields) /\ LENGTH minsK = NestInfo_nK N /\
      LENGTH mins = IndSpec_n SS /\ LENGTH ps = IndSpec_nP SS ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal
      phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) ((((fs ++ minsK) ++ mins)
      ++ [m1;m']) ++ ps) ==>
      WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList
      ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N
      c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf.
      (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
      (IndSpec_classCtor SS N c)))) /\
      L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList
      ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N
      c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf.
      (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
      (IndSpec_classCtor SS N c))))) (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
      (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (IndSpec_rule1BodyTy SS N c))’ by
    (rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
     ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base
         L) SS.toIndBase.params ps /\ L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
         (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) /\ L.Mem m1 (interp L (IndSpec_M3N L SS
         M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) /\
         FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1;m'] (consList
         ps rho)) (IndSpec_minorsCtxN SS) mins /\ FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi
         (IndSpec_recLparams SS) us) (consList (mins ++ [m1;m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK /\
         IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
         (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps
         (IndSpec_classCtor SS N c).fields fs’ by metis_tac[] >>
     ‘!kf. MEM kf (CtorSpec_recFields (IndSpec_classCtor SS N c)) ==>
         WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList
         ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N
         c).fields) (FST kf) (SND kf)) /\ (IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
         us) SS.toIndBase.lparams) ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> fs) kf (interp L
         (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++
         mins) ++ [m1;m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST
         kf) (SND kf)))’ by metis_tac[] >>
     ‘ListRel (IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps
         <| m := m'; m1 := m1; mins := mins; minsK := minsK |> fs) (CtorSpec_recFields (IndSpec_classCtor SS N c))
         (MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs
         (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS
         N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c)))’ by (irule ListRel_map >> simp[]) >>
     ‘SpineOk L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ (MAP (\kf. interp L (IndSpec_M3N L SS M N)
         (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList
         ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf)))
         (CtorSpec_recFields (IndSpec_classCtor SS N c)))) /\
         L.Mem (appList L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ (MAP (\kf. interp L (IndSpec_M3N L SS M N)
         (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList
         ps rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf)))
         (CtorSpec_recFields (IndSpec_classCtor SS N c))))) (appList L m1 [(IndSpec_ctorVal L (NestInfo_KS N)
         (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs)])’ by metis_tac[] >>
     conj_tac >-
       (irule WellDenoted_mkAppN_of_spineOk >>
        simp[WellDenoted_bvar, MEM_APPEND, MEM_MAP,interp_bvar,MAP_APPEND,MAP_MAP_o,combinTheory.o_DEF,
             interp_varsAt,shiftE_zero_zero,readEnv_consList] >>
        metis_tac[Expr_wd_of_mem_varsAt]) >>
     metis_tac[]) >>
  ‘!vs. FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N
      (IndSpec_classCtor SS N c)) vs ==>
      WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList vs rho)
      (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0
      (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N
      c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c)))) /\
      L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList vs rho)
      (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0
      (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N
      c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))))) (interp L (IndSpec_M3N L SS M
      N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList vs rho) (IndSpec_rule1BodyTy SS N c))’ by
    (gen_tac >> disch_tac >>
     at IndSpec_fits_ruleCtxN_split [‘env’,‘SS’,‘N’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘rho’,‘(IndSpec_classCtor
         SS N c)’,‘vs’] >>
     qpat_x_assum ‘?a b d e f g. vs = _ /\ _’
       (Q.X_CHOOSE_THEN ‘fvs’ (Q.X_CHOOSE_THEN ‘km’ (Q.X_CHOOSE_THEN ‘nm’
         (Q.X_CHOOSE_THEN ‘mot1’ (Q.X_CHOOSE_THEN ‘mot’ (Q.X_CHOOSE_THEN ‘pvs’ (CONJUNCTS_THEN2 SUBST_ALL_TAC strip_assume_tac))))))) >>
     qpat_assum ‘!fs minsK mins m1 m' ps. _ ==> FitsVals _ _ _ _ _ _ ==> WellDenoted _ _ _ _ _ /\ _’
       (fn th => at th [‘fvs’,‘km’,‘nm’,‘mot1’,‘mot’,‘pvs’]) >>
     PURE_REWRITE_TAC[consList_append] >>
     RULE_ASSUM_TAC (PURE_REWRITE_RULE [consList_append]) >> conj_tac >> assumption) >>
  (* Abstract the typed body over the whole rule context. *)
  at (semantic mkLams_ok) [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(IndSpec_ruleCtxN
      SS N (IndSpec_classCtor SS N c))’,‘(Expr_mkAppN
      (Expr_bvar ((LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH
      (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields)
      (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))))’,‘(IndSpec_rule1BodyTy
      SS N c)’,‘rho’] >>
  (* The constructor value is an admissible major. *)
  ‘FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N
      (IndSpec_classCtor SS N c)) ((((fs0 ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0)’ by metis_tac[] >>
  ‘L.Mem (IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) N) j fs0) (IndSpec_classAt L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) N ps0)’ by
    (Cases_on ‘IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’ >-
       (simp[IndSpec_ctorVal_def] >> irule IndSpec_pt_mem_classAt >> metis_tac[]) >>
     ‘IndSpec_ClassFits L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N
         (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0
         (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0))
         (\x. T) ps0 (IndSpec_classCtor SS N c).fields fs0’ by metis_tac[] >>
     ‘IndSpec_ClassLaws L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0’ by metis_tac[IndSpec_classLaws] >>
     ‘L.Mem (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0
         (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0))
         (L.univv (IndSpec_u0 SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)))’ by simp[IndSpec_Fam_mem_univ] >>
     fs[IndSpec_ctorVal_def,IndSpec_KS_tagOf,IndSpec_ClassLaws_def,IndSpec_ClassIntro_def,IndSpec_classAt_def] >>
     metis_tac[]) >>
  ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L
      ps0) SS.toIndBase.indices (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) N ps0)’ by metis_tac[] >>
  PURE_REWRITE_TAC[
    MATCH_MP (SPEC_ALL interp_instL) (ASSUME “SetLib (L:'V lib)”),
    MATCH_MP (SPEC_ALL WellDenoted_instL) (ASSUME “SetLib (L:'V lib)”),
    IndSpec_rule1Rhs_def,LET_THM] >> BETA_TAC >>
  (* At Prop both sides equal the point; otherwise use the graph equation. *)
  conj_tac >-
    (Cases_on ‘IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)’ >-
       (at IndSpec_rec1Set_eq [‘env’,‘SS’,‘N’,‘M’,‘phi’,‘rho’,‘us’] >>
        ‘L.Mem (appList L mot10 [(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi
            (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs0)]) (SetLib_typeU L (Level_eval (Level_substVal
            phi (IndSpec_recLparams SS) us) (IndSpec_ell SS)))’ by
          (at IndSpec_Reader_motive1Ok_of_mem
             [‘SS’,‘N’,‘L’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘env’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal
                 phi (IndSpec_recLparams SS) us)’,‘ps0’,‘mot0’,‘mot10’,‘rho’,‘(IndSpec_ctorVal
                 L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
                 SS.toIndBase.lparams) N) j fs0)’] >> assumption) >>
        ‘Level_eval (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_ell SS) = 0’ by fs[IndSpec_qv_def] >>
        qpat_x_assum ‘L.Mem (interp L _ _ _ (Expr_mkLams _ _)) _’ (assume_tac o REWRITE_RULE [MATCH_MP (SPEC_ALL interp_mkPis) (ASSUME “SetLib
            (L:'V lib)”)]) >>
        at (semantic appList_mem_of_piCtx) [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘rho’,‘(IndSpec_ruleCtxN
            SS N (IndSpec_classCtor SS N c))’,‘\r.
            interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r (IndSpec_rule1BodyTy SS
            N c)’,
           ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams
               (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor
               SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++
               MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf)))
               (CtorSpec_recFields (IndSpec_classCtor SS N c)))))’,‘((((fs0
               ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0)’] >>
        ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList
            ((minsK0 ++ mins0) ++ [mot10;mot0]) (consList ps0 rho))) (IndSpec_rule1BodyTy SS N c) = appList L mot10
            [(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
            SS.toIndBase.lparams) N) j fs0)]’ by metis_tac[] >>
        qpat_x_assum ‘L.Mem _ (interp _ _ _ (consList _ _) (IndSpec_rule1BodyTy _ _ _))’
          (assume_tac o PURE_REWRITE_RULE [consList_append]) >>
        qpat_x_assum ‘interp _ _ _ _ (IndSpec_rule1BodyTy _ _ _) = _’
          (assume_tac o PURE_REWRITE_RULE [consList_append]) >>
        ‘L.Mem (appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho
            (Expr_mkLams (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (Expr_mkAppN (Expr_bvar ((LENGTH
            (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS
            N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND
            kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c)))))) (REVERSE ((((fs0 ++ minsK0) ++ mins0) ++
            [mot10;mot0]) ++ ps0))) (appList L mot10 [(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP
            (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs0)])’ by metis_tac[] >>
        ‘L.Mem (appList L mot10 [(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi
            (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs0)]) (L.univv 0)’ by
          (qpat_assum ‘Level_eval (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_ell SS) = 0’ (fn h =>
             qpat_assum ‘L.Mem (appList L mot10 [(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP
                 (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N) j fs0)]) (SetLib_typeU L _)’
               (mp_tac o PURE_REWRITE_RULE [h, MATCH_MP (SPEC_ALL SetLib_mem_typeU_zero) (ASSUME “SetLib (L:'V lib)”)])) >>
           simp[]) >>
        ‘(appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams
            (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS
            N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP
            (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf)))
            (CtorSpec_recFields (IndSpec_classCtor SS N c)))))) (REVERSE ((((fs0 ++ minsK0) ++ mins0) ++ [mot10;mot0])
            ++ ps0))) = L.pt’ by metis_tac[SetLib_eq_pt_of_mem_univ_zero] >>
        simp[lamCtx_eq_pt,appList_pt]) >>
     ‘~IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’ by metis_tac[IndSpec_z_false_of_q] >>
     ‘IndSpec_ClassFits L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N
         (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0
         (IndSpec_memberIdx L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0))
         (\x. T) ps0 (IndSpec_classCtor SS N c).fields fs0’ by metis_tac[] >>
     ‘(IndSpec_ctorVal L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
         SS.toIndBase.lparams) N) j fs0) = L.tag j (L.tuple (REVERSE fs0))’ by simp[IndSpec_ctorVal_def,IndSpec_KS_tagOf] >>
     at IndSpec_rec1_app_mem [‘env’,‘SS’,‘N’,‘M’,‘phi’,‘rho’,‘us’,‘ps0’,‘mot10’,‘mot0’,‘mins0’,‘minsK0’,‘(IndSpec_ctorVal
         L (NestInfo_KS N) (IndSpec_lsK SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
         N) j fs0)’] >>
     ‘IndSpec_ClassLaws L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0’ by metis_tac[IndSpec_classLaws] >>
     ‘IndSpec_NoRecDep SS’ by metis_tac[IndSpec_noRecDepN] >>
     ‘IndSpec_DomsBounded L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0’ by metis_tac[IndSpec_domsBounded_ofN] >>
     ‘IndSpec_ContOk L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0’ by metis_tac[IndSpec_contOk] >>
     at (semantic (Q.INST [‘ls’ |-> ‘(MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’] IndSpec_rec1Sem_eq)) [‘ps0’,‘<|
         m := mot0; m1 := mot10; mins := mins0; minsK := minsK0 |>’,‘j’,‘c’,‘fs0’] >>
     ‘(MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0
         (consList ((minsK0 ++ mins0) ++ [mot10;mot0]) (consList ps0 rho))) (IndSpec_ihValN SS N (LENGTH
         (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))) = MAP
         (IndSpec_ihSemN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps0 <| m
         := mot0; m1 := mot10; mins := mins0; minsK := minsK0 |> fs0) (CtorSpec_recFields (IndSpec_classCtor SS N c))’ by
       (irule MAP_CONG >> simp[] >> metis_tac[]) >>
     ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList ((minsK0
         ++ mins0) ++ [mot10;mot0]) (consList ps0 rho))) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N
         c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf.
         (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
         (IndSpec_classCtor SS N c)))) = appList L (IndSpec_minorKAt L N minsK0 j) (REVERSE fs0 ++ (MAP (\kf. interp L
         (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList ((minsK0 ++
         mins0) ++ [mot10;mot0]) (consList ps0 rho))) (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields)
         (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))))’ by metis_tac[] >>
     ‘(appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams
         (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N
         c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf.
         (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
         (IndSpec_classCtor SS N c)))))) (REVERSE ((((fs0 ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0))) = interp L
         (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList ((minsK0 ++
         mins0) ++ [mot10;mot0]) (consList ps0 rho))) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N
         c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf.
         (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields
         (IndSpec_classCtor SS N c))))’ by
       (PURE_REWRITE_TAC[MATCH_MP (SPEC_ALL interp_mkLams) (ASSUME “SetLib (L:'V lib)”)] >>
        at (semantic appList_lamCtx) [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘rho’,‘(IndSpec_ruleCtxN
            SS N (IndSpec_classCtor SS N c))’,‘\r.
            interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r (Expr_mkAppN (Expr_bvar
            ((LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N - 1 - j)) (Expr_varsAt 0 (LENGTH
            (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH (IndSpec_classCtor SS N
            c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))))’,‘((((fs0
            ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0)’] >>
        RULE_ASSUM_TAC (PURE_REWRITE_RULE [consList_append]) >>
        PURE_REWRITE_TAC[consList_append] >> assumption) >>
     qpat_assum ‘IndSpec_rec1Sem _ _ _ _ _ _ _ _ = _’
       (assume_tac o SIMP_RULE (srw_ss()) []) >>
     metis_tac[]) >>
  conj_tac >- assumption >>
  ‘LENGTH (REVERSE ((((fs0 ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0)) = LENGTH (IndSpec_ruleCtxN SS N
      (IndSpec_classCtor SS N c))’ by
    (simp[IndSpec_length_ruleCtxN,IndSpec_oN_def] >> decide_tac) >>
  ‘TeleFitV L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis (IndSpec_ruleCtxN
      SS N (IndSpec_classCtor SS N c)) (IndSpec_rule1BodyTy SS N c)) (REVERSE ((((fs0 ++ minsK0) ++ mins0) ++
      [mot10;mot0]) ++ ps0))’ by simp[TeleFitV_mkPis] >>
  at (semantic spineOk_of_teleFitV) [‘L’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘REVERSE
      ((((fs0 ++ minsK0) ++ mins0) ++ [mot10;mot0]) ++ ps0)’,‘Expr_mkPis
      (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (IndSpec_rule1BodyTy SS N c)’,‘rho’,‘(interp
      L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N
      (IndSpec_classCtor SS N c)) (Expr_mkAppN (Expr_bvar ((LENGTH (IndSpec_classCtor SS N c).fields) + NestInfo_nK N
      - 1 - j)) (Expr_varsAt 0 (LENGTH (IndSpec_classCtor SS N c).fields) ++ MAP (\kf. (IndSpec_ihValN SS N (LENGTH
      (IndSpec_classCtor SS N c).fields) (FST kf) (SND kf))) (CtorSpec_recFields (IndSpec_classCtor SS N c))))))’] >>
  assumption
  end
QED
