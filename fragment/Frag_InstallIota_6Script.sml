Theory Frag_InstallIota_6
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5

Libs
  numLib

val arith = numLib.ARITH_TAC

datatype rule_arg = Specs of term quotation list | Premises of int | Free of term quotation list

(* Specialize a chain of quantified implications using facts already in scope. *)
fun rule_from th args tac (asl,w) =
  let
    fun feed (0, th) = th
      | feed (n, th) =
        let
          val (p, _) = dest_imp (concl th)
          fun fact p = if List.exists (aconv p) asl then ASSUME p
                       else if is_conj p then let val (a,b) = dest_conj p in CONJ (fact a) (fact b) end
                       else failwith ("Missing premise: " ^ term_to_string p);
        in feed (n-1, MP th (fact p)) end
    fun spec (q, th) =
      (Drule.ISPEC (Parse.parse_in_context (free_varsl (w::asl)) q) th
       handle HOL_ERR _ => Q.SPEC q th)
    fun step (Specs qs, th) = BETA_RULE (List.foldl spec th qs)
      | step (Free qs, th) = Q.GENL qs th
      | step (Premises n, th) = feed (n,th)
  in tac (List.foldl step th args) (asl,w) end

val setup_rule = [Specs [`L`,`lo`,`env`,`SS`], Premises 3, Specs [`M`], Premises 2]
val setup_inst = setup_rule @ [Specs [`phi`,`rho`,`us`], Premises 1]

val phir = `Level_substVal phi (IndSpec_recLparams SS) us`
val m3 = `IndSpec_M3 L SS M`

val idxv = `IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx`
val ctorv = `IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs`

val ctor_setup = [Free [`L`,`lo`,`env`,`SS`,`M`], Specs [`L`,`lo`,`env`,`SS`,`M`], Premises 5]
val oi = `IndSpec_n SS + 1`

val lsv = `MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams`
val gfun = `\r. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) r (IndSpec_ruleBodyTy SS c)`
val rrval = `interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleRhs SS c j)`

val ihsv = `(MAP (\kf. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf))) (CtorSpec_recFields c))`

(* Lean: Fragment.IndSpec.rec_rule_core  InstallIota.lean:665 *)
Theorem IndSpec_rec_rule_core:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    !j c. oEL j SS.toIndBase.ctors = SOME c ==>
    !ps mins fs m'. LENGTH ps = IndSpec_nP SS ==> LENGTH mins = IndSpec_n SS ==> LENGTH fs = LENGTH c.fields ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps ==>
    L.Mem m' (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==>
    FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho))
      (IndSpec_minorsCtx SS) mins ==>
    IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M
      (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps c.fields fs ==>
    appList L (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) us)) (REVERSE ps ++ [m'] ++ REVERSE mins ++
      REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs
      (envP L ps)) c.idx) ++ [IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
      j fs]) =
      appList L (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recLparams SS) us (IndSpec_ruleRhs SS c j))) (TAKE
        (IndSpec_nP SS + 1 + IndSpec_n SS) (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE (IndSpec_idxVals L SS M (MAP
        (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)) ++ DROP
        (IndSpec_nP SS) (REVERSE ps ++ REVERSE fs)) /\
    WellDenoted L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recLparams SS) us (IndSpec_ruleRhs SS c j)) /\
    SpineOk L (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recLparams SS) us (IndSpec_ruleRhs SS c j))) (TAKE
      (IndSpec_nP SS + 1 + IndSpec_n SS) (REVERSE ps ++ [m'] ++ REVERSE mins ++ REVERSE (IndSpec_idxVals L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)) ++ DROP
      (IndSpec_nP SS) (REVERSE ps ++ REVERSE fs))
Proof
  rpt (gen_tac ORELSE disch_tac) >> qpat_x_assum `IndLib L /\ LevelOracle lo` strip_assume_tac >>
  `IndLib L /\ LevelOracle lo` by asm_rewrite_tac[] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `j < IndSpec_n SS` by fs[oEL_EQ_EL, IndSpec_n_def] >>
  `MEM c SS.toIndBase.ctors` by fs[oEL_EQ_EL, EL_MEM] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  rule_from IndSpec_wd_ctorType (ctor_setup @ [Specs [`c`], Premises 1, Specs [phir, `rho`]]) assume_tac >>
  rule_from IndSpec_ty_ctorType (ctor_setup @ [Specs [`c`], Premises 1, Specs [phir, `rho`]]) assume_tac >>
  rule_from IndSpec_reader3 [Free [`L`,`lo`,`env`,`SS`], Specs [`L`,`lo`,`env`,`SS`], Premises 3, Specs [`M`,phir]] assume_tac >>
  `IndSpec_Reader L SS env M (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us)` by fs[IndSpec_Reader2_def] >>
  `IndSpec_NestFit L SS M (Level_substVal phi (IndSpec_recLparams SS) us)` by simp[IndSpec_NestFit_of_plain] >>
  rule_from IndSpec_Reader_idxFit_of_wd
    [Free [`L`,`SS`,`env`,`M`,`phi`,`FF`,`M'`,`phi'`,`c`,`rho`],
     Specs [`L`,`SS`,`env`,`M`,phir,`IndSpec_Fam L SS M`,m3,phir,`c`,`rho`], Premises 7] (assume_tac o Q.GEN `ps`) >>
  `!ps0 fs0. LENGTH ps0 = IndSpec_nP SS ==>
     FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps0 ==>
     IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0) ps0 c.fields fs0 ==>
     (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
       IndSpec_IdxFitAt L SS M (Level_substVal phi (IndSpec_recLparams SS) us) ps0 (IndSpec_earlier fs0 k) f) /\
     FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (envP L ps0) SS.toIndBase.indices
       (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs0 (envP L ps0)) c.idx)` by
    (map_every qx_gen_tac [`ps0`,`fs0`] >> rpt disch_tac >>
     qpat_x_assum `!ps. _ ==> _ ==> CtxWD _ _ _ _ _ /\ _`
       (fn th => rule_from th [Specs [`ps0`], Premises 2] (fn t =>
          rule_from (CONJUNCT2 t) [Specs [`fs0`], Premises 1] (ACCEPT_TAC o CONJUNCT2)))) >>
  qpat_assum `!ps0 fs0. LENGTH ps0 = IndSpec_nP SS ==> _` (fn th => rule_from th [Specs [`ps`,`fs`], Premises 3] strip_assume_tac) >>
  rule_from IndSpec_domsBounded_of
    [Free [`L`,`lo`,`env`,`SS`,`M`], Specs [`L`,`lo`,`env`,`SS`,`M`], Premises 5,
     Specs [phir,`rho`,`ps`], Premises 2] assume_tac >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDep] >>
  `IndSpec_ContOk L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps` by simp[IndSpec_contOk_of_plain] >>
  `L.Mem (IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs)
    (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx))` by
    (irule IndSpec_ctorVal_mem_Fam >> asm_rewrite_tac[] >> metis_tac[]) >>
  rule_from IndSpec_rec_app_mem
    (setup_inst @ [Specs [`ps`,`m'`,`mins`,idxv,ctorv], Premises 7]) (assume_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) >>
  rule_from IndSpec_fits_ruleCtx (setup_rule @ [Specs [phir,`rho`,`c`], Premises 1]) assume_tac >>
  `FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtx SS c) (fs ++ mins ++ [m'] ++ ps)` by
    (qpat_assum `!fs mins m' ps. _ ==> _ ==> _ ==> (FitsVals _ _ _ _ _ _ <=> _)` (fn th => rule_from th [Specs [`fs`,`mins`,`m'`,`ps`], Premises 3] (fn t => simp[t]))) >>
  `!ps0 mins0 fs0 m0. LENGTH ps0 = IndSpec_nP SS ==> LENGTH mins0 = IndSpec_n SS ==>
    TAKE (IndSpec_nP SS + 1 + IndSpec_n SS) (REVERSE ps0 ++ [m0] ++ REVERSE mins0 ++ REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)) ++
      DROP (IndSpec_nP SS) (REVERSE ps0 ++ REVERSE fs0) = REVERSE (fs0 ++ mins0 ++ [m0] ++ ps0)` by
    (rpt gen_tac >> rpt disch_tac >>
     sg `IndSpec_nP SS + 1 + IndSpec_n SS = LENGTH ((REVERSE ps0 ++ [m0]) ++ REVERSE mins0)`
     >- simp[] >> pop_assum SUBST1_TAC >>
     sg `IndSpec_nP SS = LENGTH (REVERSE ps0)` >- simp[] >> pop_assum SUBST1_TAC >>
     simp[APPEND_ASSOC, TAKE_LENGTH_APPEND, DROP_LENGTH_APPEND, REVERSE_APPEND, REVERSE_DEF]) >>
  `!fs0 mins0 m0 ps0. LENGTH fs0 = LENGTH c.fields ==> LENGTH mins0 = IndSpec_n SS ==>
    consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho)) (LENGTH c.fields + IndSpec_n SS - 1 - j) =
    IndSpec_minorAt L SS mins0 j` by
    (rpt gen_tac >> rpt disch_tac >>
     sg `LENGTH c.fields + IndSpec_n SS - 1 - j = (IndSpec_n SS - 1 - j) + LENGTH fs0`
     >- (qpat_assum `LENGTH fs0 = LENGTH c.fields` (fn t => rewrite_tac[t]) >> qpat_assum `j < IndSpec_n SS` mp_tac >> arith) >>
     pop_assum SUBST1_TAC >>
     `IndSpec_n SS - 1 - j < LENGTH mins0` by (qpat_assum `LENGTH mins0 = IndSpec_n SS` (fn t => rewrite_tac[t]) >> qpat_assum `j < IndSpec_n SS` mp_tac >> arith) >>
     rewrite_tac[consList_ge,consList_append,IndSpec_minorAt_def] >>
     simp[IndSpec_consList_getD]) >>
  `!fs0 mins0 m0 ps0. LENGTH fs0 = LENGTH c.fields ==> LENGTH mins0 = IndSpec_n SS ==>
    MAP (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho)))) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c)) = REVERSE fs0 ++ (MAP (\kf. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf))) (CtorSpec_recFields c))` by
    (rpt gen_tac >> rpt disch_tac >>
     simp[MAP_APPEND, MAP_MAP_o, combinTheory.o_DEF, interp_varsAt, shiftE_zero_zero, readEnv_consList]) >>
  `!fs0 mins0 m0 ps0. LENGTH fs0 = LENGTH c.fields ==> LENGTH mins0 = IndSpec_n SS ==>
    interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (Expr_mkAppN (Expr_bvar (LENGTH c.fields + IndSpec_n SS - 1 - j)) (Expr_varsAt 0 (LENGTH c.fields) ++ MAP (\kf. IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf)) (CtorSpec_recFields c))) = appList L (IndSpec_minorAt L SS mins0 j) (REVERSE fs0 ++ (MAP (\kf. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf))) (CtorSpec_recFields c)))` by
    (rpt gen_tac >> rpt disch_tac >> simp[interp_mkAppN_appList, interp_bvar]) >>
  `!fs0 mins0 m0 ps0. LENGTH fs0 = LENGTH c.fields ==> LENGTH mins0 = IndSpec_n SS ==>
    LENGTH ps0 = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps0 ==>
    IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0) ps0 c.fields fs0 ==>
    interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ruleBodyTy SS c) = appList L m0
      (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList fs0 (envP L ps0)) c.idx) ++ [IndSpec_ctorVal L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) j fs0])` by
    (map_every qx_gen_tac [`fs0`,`mins0`,`m0`,`ps0`] >> rpt disch_tac >>
     qpat_assum `!ps0 fs0. LENGTH ps0 = IndSpec_nP SS ==> _` (fn th => rule_from th [Specs [`ps0`,`fs0`], Premises 3] (assume_tac o CONJUNCT1)) >>
     `LENGTH ([]:'V list) = 0` by simp[] >>
     `LENGTH (mins0 ++ [m0]) = IndSpec_n SS + 1` by simp[] >>
     `0 < IndSpec_n SS + 1` by simp[] >>
     `List_getD (mins0 ++ [m0]) (IndSpec_n SS) L.pt = m0` by metis_tac[IndSpec_getD_append_length] >>
     rule_from IndSpec_Reader2_read_concl
       [Free [`L`,`SS`,`env`,`M`,`phi`,`M'`,`phi'`,`j`,`c`,`ihsE`,`nIh`,`fs`,`os`,`oo`,`ps`,`rho`],
        Specs [`L`,`SS`,`env`,`M`,phir,m3,phir,`j`,`c`,`[]:'V list`,`0`,`fs0`,`mins0 ++ [m0]`,oi,`ps0`,`rho`], Premises 13]
       (fn th => mp_tac th >> simp[IndSpec_ruleBodyTy_def, consList_nil, GSYM ADD_ASSOC])) >>
  rule_from IndSpec_wd_ruleType (ctor_setup @ [Specs [`c`], Premises 1, Specs [phir, `rho`]]) assume_tac >>
  `WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleRhs SS c j) /\
    L.Mem (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleRhs SS c j)) (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleType SS c))` by
    (SIMP_TAC bool_ss [IndSpec_ruleRhs_def, IndSpec_ruleType_def, LET_THM] >>
     irule mkLams_ok >> asm_rewrite_tac[] >> conj_tac >>
     TRY (fs[IndSpec_ruleType_def] >> NO_TAC) >>
     qx_gen_tac `vs` >> disch_tac >>
     rule_from IndSpec_fits_ruleCtx_split [Specs [`L`,`env`,`SS`,`M`,phir,`rho`,`c`,`vs`], Premises 3]
       (qx_choose_then `fs0` (qx_choose_then `mins0` (qx_choose_then `m0` (qx_choose_then `ps0`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC strip_assume_tac))))) >>
     qpat_assum `!fs mins m' ps. _ ==> _ ==> _ ==> (FitsVals _ _ _ _ _ _ <=> _)` (fn th => rule_from th [Specs [`fs0`,`mins0`,`m0`,`ps0`], Premises 3]
       (fn t => rule_from (fst (EQ_IMP_RULE t)) [Premises 1] strip_assume_tac)) >>
     `!kf. MEM kf (CtorSpec_recFields c) ==>
       WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf)) /\
       IndSpec_IhTyped L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0 m0 fs0 kf
         (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf)))` by
       (qx_gen_tac `kf` >> disch_tac >>
        rule_from IndSpec_ihVal_ok (setup_inst @ [Specs [`c`], Premises 1, Specs [`kf`], Premises 1,
          Specs [`fs0`,`mins0`,`m0`,`ps0`], Premises 7]) (fn t => ACCEPT_TAC (CONJ (CONJUNCT1 t) (CONJUNCT1 (CONJUNCT2 t))))) >>
     `ListRel (IndSpec_IhTyped L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps0 m0 fs0) (CtorSpec_recFields c) (MAP (\kf. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf))) (CtorSpec_recFields c))` by
       (irule ListRel_map >> simp[]) >>
     rule_from IndSpec_minorOk_of_fits (ctor_setup @ [Specs [phir,`rho`,`ps0`], Premises 2,
         Specs [`m0`], Premises 1, Specs [`mins0`], Premises 2, Specs [`j`,`c`], Premises 1, Specs [`fs0`], Premises 1,
         Specs [ihsv], Premises 1]) strip_assume_tac >>
     sg `consList (fs0 ++ mins0 ++ [m0] ++ ps0) rho = (consList fs0 (consList (mins0 ++ [m0]) (consList ps0 rho)))`
     >- simp[consList_append] >> pop_assum SUBST1_TAC >>
     conj_tac
     >- (irule WellDenoted_mkAppN_of_spineOk >>
         asm_simp_tac bool_ss [WellDenoted_bvar, interp_bvar, MEM_APPEND, MEM_MAP, PULL_EXISTS] >>
         metis_tac[Expr_wd_of_mem_varsAt]) >>
     asm_simp_tac bool_ss []) >>
  `TeleFitV L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleType SS c) (REVERSE (fs ++ mins ++ [m'] ++ ps))` by
    (rewrite_tac[IndSpec_ruleType_def] >>
     `LENGTH (REVERSE (fs ++ mins ++ [m'] ++ ps)) = LENGTH (IndSpec_ruleCtx SS c)` by
       (simp[IndSpec_length_ruleCtx] >> arith) >>
     rule_from TeleFitV_mkPis [Free [`L`], Specs [`L`], Premises 1,
         Specs [m3,phir,`IndSpec_ruleCtx SS c`,`REVERSE (fs ++ mins ++ [m'] ++ ps)`,`IndSpec_ruleBodyTy SS c`,`rho`], Premises 1]
       (fn t => simp[t])) >>
  `consList (fs ++ mins ++ [m'] ++ ps) rho = consList fs (consList (mins ++ [m']) (consList ps rho))` by
    simp[consList_append] >>
  simp[WellDenoted_instL, interp_instL] >> conj_tac
  >- (Cases_on `IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)`
      >- (rule_from IndSpec_recSet_eq setup_inst (fn t => REWRITE_TAC[t]) >>
          simp[lamCtx_eq_pt, appList_pt] >>
          `L.Mem (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleRhs SS c j))
            (piCtx L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) rho (IndSpec_ruleCtx SS c) (\r. interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) r (IndSpec_ruleBodyTy SS c)))` by
            (rule_from interp_mkPis [Free [`L`], Specs [`L`], Premises 1,
              Specs [m3,phir,`IndSpec_ruleCtx SS c`,`IndSpec_ruleBodyTy SS c`,`rho`]]
              (fn th => qpat_assum `L.Mem (interp _ _ _ _ (IndSpec_ruleRhs SS c j)) (interp _ _ _ _ (IndSpec_ruleType SS c))`
                (ACCEPT_TAC o REWRITE_RULE [IndSpec_ruleType_def, th]))) >>
          rule_from appList_mem_of_piCtx [Free [`L`], Specs [`L`], Premises 1,
            Specs [m3,phir,`rho`,`IndSpec_ruleCtx SS c`,gfun,rrval,`fs ++ mins ++ [m'] ++ ps`], Premises 2]
            (fn th => qpat_assum `consList (fs ++ mins ++ [m'] ++ ps) rho = _`
              (fn h => assume_tac (REWRITE_RULE [h] th))) >>
          rule_from IndSpec_Reader_fibre_univ_zero
            [Specs [`L`,`env`,`SS`,`M`,m3,phir,phir], Premises 4,
             Specs [`ps`,`m'`,idxv,ctorv,`rho`], Premises 5] assume_tac >>
          qpat_x_assum `L.Mem (appList L (interp _ _ _ _ (IndSpec_ruleRhs SS c j)) _) _`
            (fn th => assume_tac th >> qpat_assum `!fs0 mins0 m0 ps0. _ ==> _ ==> _ ==> _ ==> _ ==> (interp _ _ _ _ (IndSpec_ruleBodyTy SS c) = _)`
              (fn t => rule_from t [Specs [`fs`,`mins`,`m'`,`ps`], Premises 5]
                (fn h => assume_tac (REWRITE_RULE [h] th)))) >>
          irule EQ_SYM >> irule SetLib_eq_pt_of_mem_univ_zero >> asm_rewrite_tac[] >>
          metis_tac[])
      >> `SS.toIndBase.large` by metis_tac[IndSpec_large_of_q_false] >>
      `IndSpec_Uniq L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)` by
        (`IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ==> IndSpec_Uniq L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)` by
           (disch_tac >> rule_from IndSpec_uniq_of (ctor_setup @ [Specs [phir], Premises 2]) ACCEPT_TAC) >>
         rewrite_tac[IndSpec_Uniq_def] >> disch_tac >>
         qpat_assum `IndSpec_z SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ==> IndSpec_Uniq L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)`
           (fn t => rule_from t [Premises 1] (fn h =>
             rule_from (REWRITE_RULE [IndSpec_Uniq_def] h) [Premises 1] ACCEPT_TAC))) >>
      rule_from IndSpec_recSem_eq [Free [`L`,`SS`,`M`,`ls`,`ps`], Specs [`L`,`SS`,`M`,lsv,`ps`], Premises 6,
        Specs [`j`,`c`,`fs`], Premises 2, Specs [`m'`,`mins`]] (fn t => asm_simp_tac bool_ss [] >> rewrite_tac[t]) >>
      asm_simp_tac bool_ss [IndSpec_ruleRhs_def, LET_THM, interp_mkLams, appList_lamCtx] >>
      AP_TERM_TAC >> AP_TERM_TAC >> irule MAP_CONG >> simp[] >> qx_gen_tac `kf` >> disch_tac >>
      rule_from IndSpec_ihVal_ok (setup_inst @ [Specs [`c`], Premises 1, Specs [`kf`], Premises 1,
        Specs [`fs`,`mins`,`m'`,`ps`], Premises 7]) (fn t => metis_tac[CONJUNCT2 (CONJUNCT2 t)])) >>
  rule_from spineOk_of_teleFitV [Specs [`L`], Premises 1,
    Specs [m3,phir,`REVERSE (fs ++ mins ++ [m'] ++ ps)`,`IndSpec_ruleType SS c`,`rho`,rrval], Premises 3] ACCEPT_TAC
QED
