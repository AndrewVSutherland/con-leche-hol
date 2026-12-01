Theory Frag_NestIota_14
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
  Frag_NestIota_12 Frag_NestIota_13

Libs
  intLib

Theorem coreN_getD_append:
  !xs ys i (d:'a). List_getD (xs ++ ys) (i + LENGTH xs) d = List_getD ys i d
Proof
  Induct >> fs[List_getD_def,ADD_CLAUSES,oEL_def]
QED

Theorem coreN_consList_getD:
  !vs rho i (d:'a). i < LENGTH vs ==> consList vs rho i = List_getD vs i d
Proof
  simp[consList_lt,List_getD_def,oEL_THM,Option_getD_def]
QED

Theorem coreN_spine:
  !ps mins minsK m1 m fs (iss:'a list).
  TAKE (LENGTH ps + 2 + (LENGTH mins + LENGTH minsK))
     (REVERSE ps ++ [m;m1] ++ REVERSE mins ++ REVERSE minsK ++ REVERSE iss) ++
  DROP (LENGTH ps) (REVERSE ps ++ REVERSE fs) =
  REVERSE (fs ++ minsK ++ mins ++ [m1;m] ++ ps)
Proof
  rpt gen_tac >>
  `TAKE (LENGTH ps + 2 + (LENGTH mins + LENGTH minsK))
    ((REVERSE ps ++ [m;m1] ++ REVERSE mins ++ REVERSE minsK) ++ REVERSE iss) =
    REVERSE ps ++ [m;m1] ++ REVERSE mins ++ REVERSE minsK` by
    (mp_tac (Q.SPECL [`REVERSE ps ++ [m;m1] ++ REVERSE mins ++ REVERSE minsK`,
                     `REVERSE iss`] TAKE_LENGTH_APPEND) >>
     simp[] >> `LENGTH ps + 2 + (LENGTH mins + LENGTH minsK) =
                    LENGTH ps + (2 + (LENGTH mins + LENGTH minsK))` by decide_tac >>
     fs[ADD_ASSOC]) >>
  `DROP (LENGTH ps) (REVERSE ps ++ REVERSE fs) = REVERSE fs` by
    (mp_tac (Q.SPECL [`REVERSE ps`,`REVERSE fs`] DROP_LENGTH_APPEND) >> simp[]) >>
  fs[APPEND_ASSOC,REVERSE_APPEND]
QED

Theorem coreN_env:
  consList (ff ++ kk ++ mm ++ [a;b] ++ pp) rho =
    consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))
Proof
  simp[consList_append]
QED

fun core_feed finish th qs (asl,w) =
  let fun go th qs =
    if is_forall (concl th) andalso not (null qs) then
      go (Q.SPEC (hd qs) th) (tl qs)
    else if is_imp (concl th) then
      let val (p,_) = dest_imp (concl th)
          val hp = TAC_PROOF ((asl,p), FIRST_ASSUM ACCEPT_TAC ORELSE asm_simp_tac bool_ss [])
      in go (MP th hp) qs end
    else if null qs then finish th (asl,w)
    else NO_TAC (asl,w)
      fun libvar tm = List.find (fn v => fst (dest_var v) = "L") (all_vars tm)
      val th' =
        case (libvar (concl th), libvar w) of
          (SOME old, SOME actual) => INST_TYPE (match_type (type_of old) (type_of actual)) th
        | _ => th
  in go th' qs end

(* Lean: Fragment.IndSpec.rec_rule_coreN  NestIota.lean:2177 *)
Theorem IndSpec_rec_rule_coreN:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !j c. (oEL j SS.toIndBase.ctors = SOME c) ==> !ps mins minsK fs m' m1. (LENGTH ps = IndSpec_nP SS) ==>
    (LENGTH mins = IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> (LENGTH fs = LENGTH c.fields) ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))
    (base L) SS.toIndBase.params ps ==> L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L
    SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS
    N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1;
    m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal
    phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N)
    minsK ==> IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) ps) ps c.fields fs ==> ((appList L (IndSpec_M3N L SS M N SS.toIndBase.recName (MAP
    (Level_eval phi) us)) (((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++ REVERSE
    (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
    (consList fs (envP L ps)) c.idx)) ++ [IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams
    SS) us) SS.toIndBase.lparams) j fs]) = appList L (interp L (IndSpec_M3N L SS M N) phi rho (Expr_instL
    (IndSpec_recLparams SS) us (IndSpec_ruleRhsN SS N c j))) (TAKE ((IndSpec_nP SS + 2) + (IndSpec_n SS +
    NestInfo_nK N)) ((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++ REVERSE minsK) ++ REVERSE (IndSpec_idxVals
    L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L
    ps)) c.idx)) ++ DROP (IndSpec_nP SS) (REVERSE ps ++ REVERSE fs))) /\ (WellDenoted L (IndSpec_M3N L SS M N)
    phi rho (Expr_instL (IndSpec_recLparams SS) us (IndSpec_ruleRhsN SS N c j)) /\ SpineOk L (interp L
    (IndSpec_M3N L SS M N) phi rho (Expr_instL (IndSpec_recLparams SS) us (IndSpec_ruleRhsN SS N c j))) (TAKE
    ((IndSpec_nP SS + 2) + (IndSpec_n SS + NestInfo_nK N)) ((((REVERSE ps ++ [m'; m1]) ++ REVERSE mins) ++
    REVERSE minsK) ++ REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)) ++ DROP (IndSpec_nP SS) (REVERSE ps ++ REVERSE
    fs))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `IndLib L` by fs[] >> `LevelOracle lo` by fs[] >>
  `MEM c SS.toIndBase.ctors /\ j < IndSpec_n SS` by
     (fs[oEL_EQ_EL,IndSpec_n_def] >> metis_tac[EL_MEM]) >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_OkN_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_OkN_freshI] >>
  `IndSpec_Reader2 L env SS M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)` by
    (irule IndSpec_reader3N >> metis_tac[]) >>
  `IndSpec_Reader L SS env M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_Fam L SS M) (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)` by fs[IndSpec_Reader2_def] >>
  `IndSpec_NestFit L SS M (Level_substVal phi (IndSpec_recLparams SS) us)` by (irule IndSpec_nestFit >> metis_tac[]) >>
  `(!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f)` by
     metis_tac[IndSpec_Scoped_def] >>
  `WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ctorType SS c)` by
     (irule IndSpec_wd_ctorTypeN >> metis_tac[]) >>
  `SetLib_IsTy L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ctorType SS c))` by
     (irule IndSpec_ty_ctorTypeN >> metis_tac[]) >>
  `!pp ff. LENGTH pp = IndSpec_nP SS ==>
     FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params pp ==>
     IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) pp) pp c.fields ff ==>
     (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
        IndSpec_IdxFitAt L SS M (Level_substVal phi (IndSpec_recLparams SS) us) pp (IndSpec_earlier ff k) f) /\
     FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L pp) SS.toIndBase.indices
        (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ff (envP L pp)) c.idx)` by
    (rpt (gen_tac ORELSE disch_tac) >>
     core_feed (fn th => core_feed (ACCEPT_TAC o CONJUNCT2) (CONJUNCT2 th) [`ff`])
        (Q.INST [`phi` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `phi'` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `M'` |-> `(IndSpec_M3N L SS M N)`,
                 `FF` |-> `IndSpec_Fam L SS M`, `ps` |-> `pp`] IndSpec_Reader_idxFit_of_wd) []) >>
  `FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
        (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)` by
    (first_assum (fn th => core_feed (ACCEPT_TAC o CONJUNCT2) th [`ps`,`fs`])) >>
  `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N c) (fs ++ minsK ++ mins ++ [m1;m'] ++ ps)` by
    (core_feed (fn th => mp_tac th >> asm_simp_tac bool_ss [])
         IndSpec_fits_ruleCtxN [`env`,`SS`,`N`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`c`,`fs`,`minsK`,`mins`,`m1`,`m'`,`ps`]) >>
  `!ff kk mm a b pp. LENGTH ff = LENGTH c.fields ==> LENGTH kk = NestInfo_nK N ==>
     LENGTH mm = IndSpec_n SS ==>
     (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))
       (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j) = IndSpec_minorAt L SS mm j` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j =
      ((IndSpec_n SS - 1 - j) + LENGTH kk) + LENGTH ff` by (fs[] >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >>
     rewrite_tac[consList_ge,GSYM APPEND_ASSOC] >>
     rewrite_tac[consList_append,consList_ge] >>
     `IndSpec_n SS - 1 - j < LENGTH mm` by (fs[] >> intLib.ARITH_TAC) >>
     simp[IndSpec_minorAt_def,coreN_consList_getD]) >>
  `!ff kk mm a b pp. LENGTH ff = LENGTH c.fields ==> LENGTH kk = NestInfo_nK N ==>
     LENGTH mm = IndSpec_n SS ==>
     MAP (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)) =
     REVERSE ff ++ MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
        (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf)) (CtorSpec_recFields c)` by
    (rpt (gen_tac ORELSE disch_tac) >>
     simp[MAP_APPEND,MAP_MAP_o,o_DEF,interp_varsAt,shiftE_zero_zero,readEnv_consList]) >>
  `!ff kk mm a b pp. LENGTH ff = LENGTH c.fields ==> LENGTH kk = NestInfo_nK N ==>
     LENGTH mm = IndSpec_n SS ==> LENGTH pp = IndSpec_nP SS ==>
     FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params pp ==>
     IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) pp) pp c.fields ff ==>
     interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))
        (IndSpec_ruleBodyTyN SS N c) =
     appList L b (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ff (envP L pp)) c.idx) ++
        [IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j ff])` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `(!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
         IndSpec_IdxFitAt L SS M (Level_substVal phi (IndSpec_recLparams SS) us) pp (IndSpec_earlier ff k) f)` by
       (first_assum (fn th => core_feed (ACCEPT_TAC o CONJUNCT1) th [`pp`,`ff`])) >>
     `LENGTH ([]:'V list) = 0` by simp[] >>
     `LENGTH (kk ++ mm ++ [a;b]) = IndSpec_oN SS N` by
       (simp[IndSpec_oN_def] >> intLib.ARITH_TAC) >>
     `0 < IndSpec_oN SS N` by simp[IndSpec_oN_def] >>
     `IndSpec_oN SS N - 1 = 1 + LENGTH (kk ++ mm)` by
       (simp[IndSpec_oN_def] >> intLib.ARITH_TAC) >>
     `List_getD (kk ++ mm ++ [a;b]) (IndSpec_oN SS N - 1) L.pt = b` by
       (pop_assum SUBST1_TAC >> rewrite_tac[coreN_getD_append] >> simp[List_getD_def,oEL_def,Option_getD_def]) >>
     core_feed (fn th => mp_tac th >> simp[consList_nil,IndSpec_ruleBodyTyN_def])
       (Q.INST [`phi` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `phi'` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `M'` |-> `(IndSpec_M3N L SS M N)`,
                `fs` |-> `ff`, `ps` |-> `pp`, `ihsE` |-> `[]`, `nIh` |-> `0`,
                `os` |-> `kk ++ mm ++ [a;b]`, `oo` |-> `IndSpec_oN SS N`] IndSpec_Reader2_read_concl) []) >>
  `WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c))` by
    (rewrite_tac[GSYM IndSpec_ruleTypeN_def] >> irule IndSpec_wd_ruleTypeN >> metis_tac[]) >>
  `CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recCtxN SS N)` by
    (`WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recTypeN SS N)` by
       (irule IndSpec_wd_recTypeN >> metis_tac[]) >>
     qpat_x_assum `WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_recTypeN SS N)` mp_tac >>
     simp[IndSpec_recTypeN_eq,WellDenoted_mkPis]) >>
  `WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))) /\
    L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))))
          (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c)))` by
    (irule mkLams_ok >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt (gen_tac ORELSE disch_tac) >>
     rename1 `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N c) vv` >>
     core_feed strip_assume_tac IndSpec_fits_ruleCtxN_split [`env`,`SS`,`N`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`c`,`vv`] >>
     rename1 `vv = ff ++ kk ++ mm ++ [a;b] ++ pp` >>
     qpat_x_assum `vv = _` SUBST_ALL_TAC >>
     core_feed (fn th =>
        qpat_x_assum `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N c) (ff ++ kk ++ mm ++ [a;b] ++ pp)`
          (strip_assume_tac o MATCH_MP (fst (EQ_IMP_RULE th))))
        IndSpec_fits_ruleCtxN [`env`,`SS`,`N`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`c`,`ff`,`kk`,`mm`,`a`,`b`,`pp`] >>
     `!cc. MEM cc SS.toIndBase.ctors ==> CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList pp rho) (IndSpec_fieldCtx SS cc.fields)` by
       (rpt (gen_tac ORELSE disch_tac) >>
        core_feed ACCEPT_TAC IndSpec_wdFieldCtxN [`env`,`SS`,`N`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`cc`,`pp`]) >>
     `CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList pp rho) (IndSpec_fieldCtx SS c.fields)` by metis_tac[] >>
     `FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho SS.toIndBase.params pp` by
       (core_feed (fn th => mp_tac th >> asm_simp_tac bool_ss [])
          (Q.INST [`phi` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `phi'` |-> `(Level_substVal phi (IndSpec_recLparams SS) us)`, `M'` |-> `(IndSpec_M3N L SS M N)`, `FF` |-> `IndSpec_Fam L SS M`,
                   `ps` |-> `pp`] IndSpec_Reader_fits_params) []) >>
     `CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList pp rho) (IndSpec_extrasN SS N)` by
       (core_feed ACCEPT_TAC IndSpec_wd_extrasN_of_recCtxN [`SS`,`N`,`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`pp`]) >>
     `CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [a;b] (consList pp rho)) (IndSpec_minorsCtxN SS)` by
       (core_feed (ACCEPT_TAC o CONJUNCT1) IndSpec_wd_minors_of_extrasN
         [`SS`,`N`,`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`pp`,`a`,`b`,`mm`,`rho`]) >>
     `!kf. MEM kf (CtorSpec_recFields c) ==>
        WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf) /\
        IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) pp <|m := b; m1 := a; mins := mm; minsK := []|> ff kf
          (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf))` by
       (rpt (gen_tac ORELSE disch_tac) >>
        core_feed (fn th => mp_tac th >> PairCases_on `kf` >> Cases_on `kf1` >>
          simp[IndSpec_IhTypedN_def]) IndSpec_ihValN_ok
           [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`,`c`,`kf`,`ff`,`kk`,`mm`,`a`,`b`,`pp`]) >>
     `ListRel (IndSpec_IhTypedN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) pp <|m := b; m1 := a; mins := mm; minsK := []|> ff)
         (CtorSpec_recFields c)
         (MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
           (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf)) (CtorSpec_recFields c))` by
       (irule ListRel_map >> metis_tac[]) >>
     core_feed (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) IndSpec_Reader2_minorOkN_of_fits
       [`SS`,`L`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`env`,`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`pp`,`rho`,`a`,`b`,`mm`,`j`,`c`,`ff`,
         `MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))
             ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf)) (CtorSpec_recFields c)`] >>
     `interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) =
       IndSpec_minorAt L SS mm j` by
       (simp[interp_bvar] >>
        first_assum (fn th => core_feed ACCEPT_TAC th [`ff`,`kk`,`mm`,`a`,`b`,`pp`])) >>
     `MAP (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)) =
       REVERSE ff ++ MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
        (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf)) (CtorSpec_recFields c)` by
       (first_assum (fn th => core_feed ACCEPT_TAC th [`ff`,`kk`,`mm`,`a`,`b`,`pp`])) >>
     rewrite_tac[coreN_env] >> conj_tac
     >- (irule WellDenoted_mkAppN_of_spineOk >>
         asm_simp_tac bool_ss [WellDenoted_bvar] >>
         simp[MEM_APPEND,MEM_MAP,PULL_EXISTS] >> metis_tac[Expr_wd_of_mem_varsAt])
     >- (`interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ff (consList (kk ++ mm ++ [a;b]) (consList pp rho)))
          (IndSpec_ruleBodyTyN SS N c) =
          appList L b (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ff (envP L pp)) c.idx) ++
            [IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j ff])` by
          (first_assum (fn th => core_feed ACCEPT_TAC th [`ff`,`kk`,`mm`,`a`,`b`,`pp`])) >>
         simp[interp_mkAppN_appList])) >>
  `TAKE (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N))
       (REVERSE ps ++ [m';m1] ++ REVERSE mins ++ REVERSE minsK ++ REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx)) ++
     DROP (IndSpec_nP SS) (REVERSE ps ++ REVERSE fs) = REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps)` by
    (qspecl_then [`ps`,`mins`,`minsK`,`m1`,`m'`,`fs`,`(IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx)`] mp_tac (INST_TYPE [alpha |-> ``:'V``] coreN_spine) >> asm_rewrite_tac[]) >>
  `LENGTH (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps)) = LENGTH (IndSpec_ruleCtxN SS N c)` by
    (simp[IndSpec_length_ruleCtxN,IndSpec_oN_def] >> intLib.ARITH_TAC) >>
  `L.Mem (IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx))` by
    (irule IndSpec_ctorVal_mem_Fam >>
     metis_tac[IndSpec_noRecDepN,IndSpec_domsBounded_ofN,IndSpec_contOk]) >>
  asm_simp_tac (srw_ss()) [WellDenoted_instL,interp_instL,IndSpec_ruleRhsN_def,LET_THM] >>
  conj_tac
  >- (Cases_on `IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)`
      >- (`L.Mem (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx) ++ [(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)])) (L.univv 0)` by
            (core_feed ACCEPT_TAC IndSpec_Reader_fibre_univ_zero
                [`L`,`env`,`SS`,`M`,`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`ps`,`m'`,`(IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx)`,`(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)`,`rho`]) >>
          `L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))))
            (piCtx L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtxN SS N c) (\r. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r (IndSpec_ruleBodyTyN SS N c)))` by
            (qpat_x_assum `L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))))
                (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c)))` mp_tac >>
             simp[interp_mkPis]) >>
          core_feed (assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) appList_mem_of_piCtx
            [`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`(IndSpec_ruleCtxN SS N c)`,`\r. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r (IndSpec_ruleBodyTyN SS N c)`,
                `interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c))))`,`fs ++ minsK ++ mins ++ [m1;m'] ++ ps`] >>
          `interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (minsK ++ mins ++ [m1;m']) (consList ps rho)))
            (IndSpec_ruleBodyTyN SS N c) = appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx) ++ [(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)])` by
            (first_assum (fn th => core_feed ACCEPT_TAC th [`fs`,`minsK`,`mins`,`m1`,`m'`,`ps`])) >>
          `L.Mem (appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))))
                (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps))) (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx) ++ [(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)]))` by
            (qpat_x_assum `L.Mem (appList L _ (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps))) _`
               mp_tac >> simp[coreN_env]) >>
          `(IndSpec_M3N L SS M N) SS.toIndBase.recName (MAP (Level_eval phi) us) = L.pt` by
            (core_feed (fn th => rewrite_tac[th] >> irule lamCtx_eq_pt >> simp[])
              IndSpec_recSetN_eq [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`]) >>
          simp[appList_pt] >> sym_tac >>
          core_feed (fn th => mp_tac th >> simp[]) SetLib_eq_pt_of_mem_univ_zero
            [`L`,`appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx) ++ [(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)])`,
             `appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))))
              (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps))`])
      >- (`~IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)` by metis_tac[IndSpec_z_false_of_q] >>
          `SS.nest = SOME N` by metis_tac[IndSpec_OkN_nest] >>
          `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDepN] >>
          `IndSpec_DomsBounded L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps` by metis_tac[IndSpec_domsBounded_ofN] >>
          `IndSpec_ContOk L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps` by metis_tac[IndSpec_contOk] >>
          `IndSpec_ClassLaws L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps` by metis_tac[IndSpec_classLaws] >>
          core_feed (fn th => assume_tac (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 th))))
            IndSpec_rec_app_memN [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`,`ps`,`m1`,`m'`,`mins`,`minsK`,`(IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) (c:CtorSpec).idx)`,`(IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)`] >>
          core_feed assume_tac (Q.INST [`ls` |-> `(MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)`] IndSpec_recSemN_eq)
            [`ps`,`<|m := m'; m1 := m1; mins := mins; minsK := minsK|>`,`j`,`c`,`fs`] >>
          `appList L (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c))))) (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps)) =
              interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (minsK ++ mins ++ [m1;m']) (consList ps rho))) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))` by
            (core_feed (fn th => mp_tac th >> simp[interp_mkLams,coreN_env]) appList_lamCtx
               [`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`(IndSpec_ruleCtxN SS N c)`,`\r. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)))`,`fs ++ minsK ++ mins ++ [m1;m'] ++ ps`]) >>
          `interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (minsK ++ mins ++ [m1;m']) (consList ps rho))) (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) =
            IndSpec_minorAt L SS mins j` by
            (simp[interp_bvar] >>
             first_assum (fn th => core_feed ACCEPT_TAC th [`fs`,`minsK`,`mins`,`m1`,`m'`,`ps`])) >>
          `MAP (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (minsK ++ mins ++ [m1;m']) (consList ps rho)))) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)) =
            REVERSE fs ++ MAP (\kf. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
             (consList fs (consList (minsK ++ mins ++ [m1;m']) (consList ps rho))) ((\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) kf)) (CtorSpec_recFields c)` by
            (first_assum (fn th => core_feed ACCEPT_TAC th [`fs`,`minsK`,`mins`,`m1`,`m'`,`ps`])) >>
          simp[interp_mkAppN_appList] >>
          AP_TERM_TAC >> AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
          rpt (gen_tac ORELSE disch_tac) >>
          rename1 `MEM kf (CtorSpec_recFields c)` >>
          `CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
             (core_feed ACCEPT_TAC IndSpec_wdFieldCtxN [`env`,`SS`,`N`,`M`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`rho`,`c`,`ps`]) >>
          core_feed (fn th => mp_tac (CONJUNCT2 (CONJUNCT2 th)) >> simp[]) IndSpec_ihValN_ok
            [`env`,`SS`,`N`,`M`,`phi`,`rho`,`us`,`c`,`kf`,`fs`,`minsK`,`mins`,`m1`,`m'`,`ps`]))
  >- (`TeleFitV L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c))
          (REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps))` by simp[TeleFitV_mkPis] >>
      core_feed (fn th => mp_tac th >> simp[]) spineOk_of_teleFitV
        [`L`,`(IndSpec_M3N L SS M N)`,`(Level_substVal phi (IndSpec_recLparams SS) us)`,`REVERSE (fs ++ minsK ++ mins ++ [m1;m'] ++ ps)`,
         `Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c)`,`rho`,`interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) rho (Expr_mkLams (IndSpec_ruleCtxN SS N c) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + NestInfo_nK N + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c))))`])
QED
