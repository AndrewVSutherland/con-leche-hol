Theory Frag_InstallRead1_1
Libs intLib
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

Theorem ir1_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.WellDenoted_mkLams  InstallRead1.lean:40 *)
Theorem WellDenoted_mkLams:
  IndLib L ==>
  CtxWD L M phi rho Gamma ==>
  (!vs. FitsVals L M phi rho Gamma vs ==>
        WellDenoted L M phi (consList vs rho) b) ==>
  WellDenoted L M phi rho (Expr_mkLams Gamma b)
Proof
  strip_tac >> drule ir1_setlib >> strip_tac >>
  qid_spec_tac `b` >> Induct_on `Gamma` >-
    (simp[Expr_mkLams_def] >> rpt strip_tac >>
     first_x_assum (qspec_then `[]` mp_tac) >> simp[FitsVals_def,consList_def]) >>
  rw[CtxWD_def, Expr_mkLams_def] >> first_x_assum irule >>
  simp[WellDenoted_lam] >> rpt strip_tac >>
  TRY (first_x_assum drule >> simp[] >> NO_TAC) >>
  qpat_x_assum `!vs. FitsVals _ _ _ _ (_::_) vs ==> _`
    (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def,consList_def]
QED

(* Lean: Fragment.shiftE_atCtx  InstallRead1.lean:54 *)
Theorem shiftE_atCtx:
  LENGTH ys = d ==> LENGTH ihs = l ==> LENGTH fs = nF ==>
  LENGTH os = oo ==> k <= nF ==>
  shiftE (nF - k + l) d
    (shiftE oo (nF + l + d)
      (consList ys (consList ihs (consList fs (consList os (consList ps rho)))))) =
  consList ys (consList (DROP (nF - k) fs) (consList ps rho))
Proof
  rpt strip_tac >>
  `LENGTH (ys ++ ihs ++ fs) = nF + l + d` by
    (simp[] >> intLib.ARITH_TAC) >>
  `LENGTH (ihs ++ TAKE (nF-k) fs) = nF-k+l` by
    (simp[LENGTH_TAKE_EQ,MIN_DEF] >> intLib.ARITH_TAC) >>
  `shiftE oo (nF+l+d)
     (consList (ys ++ ihs ++ fs) (consList os (consList ps rho))) =
   consList (ys ++ ihs ++ fs) (consList ps rho)` by
    (irule shiftE_consList_mid >> simp[]) >>
  pop_assum (SUBST1_TAC o SIMP_RULE bool_ss [consList_append]) >>
  `consList ys (consList ihs (consList fs (consList ps rho))) =
   consList ys (consList (ihs ++ TAKE (nF-k) fs)
     (consList (DROP (nF-k) fs) (consList ps rho)))` by
    (AP_TERM_TAC >> PURE_REWRITE_TAC[consList_append] >> AP_TERM_TAC >>
     MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [TAKE_DROP]
       (Q.SPECL [`TAKE (nF-k) fs`, `DROP (nF-k) fs`, `consList ps rho`] consList_append))) >>
  pop_assum SUBST1_TAC >> (irule shiftE_consList_mid >> simp[])
QED

(* Lean: Fragment.WellDenoted_atCtx  InstallRead1.lean:72 *)
Theorem WellDenoted_atCtx:
  IndLib L ==>
  LENGTH ys = d ==> LENGTH ihs = l ==> LENGTH fs = nF ==>
  LENGTH os = oo ==> k <= nF ==>
  (WellDenoted L M phi
    (consList ys (consList ihs (consList fs (consList os (consList ps rho)))))
    (Expr_atCtx nF k l oo d e) <=>
   WellDenoted L M phi
    (consList ys (consList (DROP (nF - k) fs) (consList ps rho))) e)
Proof
  rpt strip_tac >> drule_then assume_tac ir1_setlib >>
  drule_then (fn th => PURE_REWRITE_TAC[Expr_atCtx_def,th]) WellDenoted_liftN >>
  `shiftE (nF-k+l) d (shiftE oo (nF+l+d)
      (consList ys (consList ihs (consList fs (consList os (consList ps rho)))))) =
   consList ys (consList (DROP (nF-k) fs) (consList ps rho))` by
    (irule shiftE_atCtx >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[]
QED

(* Lean: Fragment.IndSpec.Reader.lamCtx_liftCtx_atCtx  InstallRead1.lean:83 *)
Theorem IndSpec_Reader_lamCtx_liftCtx_atCtx:
  IndLib L ==>
  IndSpec_Reader L SS env M phi FF M' phi' ==>
  !nF k l oo ihsE fs os ps rho.
    LENGTH ihsE = l ==> LENGTH fs = nF ==> LENGTH os = oo ==>
    k <= nF ==> LENGTH ps = IndSpec_nP SS ==>
    !tele.
      (!t TT. oEL t tele = SOME TT ==>
              Expr_Scoped env SS.toIndBase.lparams
                (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT) ==>
      !GG.
        lamCtx L M' phi'
          (consList ihsE (consList fs (consList os (consList ps rho))))
          (Expr_liftCtx (\t TT. Expr_atCtx nF k l oo t TT) tele) GG =
        lamCtx L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
          (consList (DROP (nF - k) fs) (envP L ps)) tele
          (\rho'. GG (consList (readEnv (LENGTH tele) rho')
            (consList ihsE (consList fs (consList os (consList ps rho))))))
Proof
  rpt strip_tac >> `SetLib L` by metis_tac[ir1_setlib] >>
  qpat_x_assum `!t TT. _` mp_tac >> qid_spec_tac `GG` >> Induct_on `tele` >-
    simp[Expr_liftCtx_def,lamCtx_def,readEnv_def,COUNT_LIST_def,consList_def] >>
  rpt gen_tac >> strip_tac >>
  `!t TT. oEL t tele = SOME TT ==>
     Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT` by
    (rpt strip_tac >>
     qpat_x_assum `!t TT. oEL t (_::_) = SOME TT ==> _`
       (qspecl_then [`SUC t`,`TT`] mp_tac) >> simp[oEL_def] >>
       simp[ADD1]) >>
  simp[Expr_liftCtx_cons,lamCtx_cons] >>
  qpat_x_assum `!t TT. oEL t tele = SOME TT ==> _` (fn hsc =>
    qpat_x_assum `!GG. _` (fn ih => simp[MATCH_MP (SPEC_ALL ih) hsc])) >>
  irule lamCtx_congr >> simp[] >>
  rpt strip_tac >>
  `LENGTH vs = LENGTH tele` by metis_tac[FitsVals_length] >>
  simp[readEnv_consList,interp_atCtx] >>
  `interp L M' phi' (consList vs (consList (DROP (nF-k) fs) (consList ps rho))) h =
   interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
     (consList vs (consList (DROP (nF-k) fs) (envP L ps))) h` by
    (`Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + LENGTH tele) h` by
       (qpat_x_assum `!t TT. oEL t (_::_) = SOME TT ==> _` (qspecl_then [`0`,`h`] mp_tac) >> simp[oEL_def]) >>
     `IndSpec_nP SS + k + LENGTH tele <= LENGTH (vs ++ DROP (nF-k) fs) + LENGTH ps` by
       (simp[] >> intLib.ARITH_TAC) >>
     metis_tac[consList_append,IndSpec_Reader_read]) >>
  simp[] >> irule SetLib_lamV_congr >> simp[] >>
  rpt strip_tac >>
  `LENGTH (x::vs) = SUC (LENGTH tele)` by simp[] >>
  simp[GSYM consList_cons,readEnv_consList]
QED

(* Lean: Fragment.CtxWD_drop  InstallRead1.lean:127 *)
Theorem CtxWD_drop:
  IndLib L ==>
  CtxWD L M phi rho Gamma ==> CtxWD L M phi rho (DROP i Gamma)
Proof
  strip_tac >> qid_spec_tac `i` >> Induct_on `Gamma` >>
  simp[CtxWD_def] >> gen_tac >> Cases_on `i` >> simp[DROP, CtxWD_def]
QED

(* Lean: Fragment.Sat_of_fits  InstallRead1.lean:134 *)
Theorem Sat_of_fits:
  IndLib L ==>
  CtxWD L M phi rho Gamma ==> FitsVals L M phi rho Gamma vs ==>
  Sat L M phi Gamma (consList vs rho)
Proof
  strip_tac >> drule ir1_setlib >> strip_tac >>
  qid_spec_tac `vs` >> Induct_on `Gamma` >- simp[Sat_def] >>
  rpt gen_tac >> Cases_on `vs` >>
  simp[FitsVals_def,CtxWD_def,consList_cons,Sat_cons] >> metis_tac[]
QED

(* Lean: Fragment.TeleFitV_instL  InstallRead1.lean:148 *)
Theorem TeleFitV_instL:
  IndLib L ==>
  (TeleFitV L M phi rho (Expr_instL ps ls TT) vs <=>
   TeleFitV L M (Level_substVal phi ps ls) rho TT vs)
Proof
  strip_tac >> drule ir1_setlib >> strip_tac >>
  qid_spec_tac `vs` >> qid_spec_tac `rho` >> Induct_on `TT` >>
  rpt gen_tac >> Cases_on `vs` >> simp[Expr_instL_def,TeleFitV_def,interp_instL]
QED

(* Lean: Fragment.piBodyV_instL  InstallRead1.lean:164 *)
Theorem piBodyV_instL:
  piBodyV rho (Expr_instL ps ls TT) vs =
  OPTION_MAP (\p. (Expr_instL ps ls (FST p), SND p)) (piBodyV rho TT vs)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `rho` >> Induct_on `TT` >>
  rpt gen_tac >> Cases_on `vs` >> simp[Expr_instL_def,piBodyV_def]
QED

(* Lean: Fragment.map_substVal_eq  InstallRead1.lean:179 *)
Theorem map_substVal_eq:
  ALL_DISTINCT ps ==>
  !ls. LENGTH ls = LENGTH ps ==>
       MAP (Level_substVal phi ps ls) ps = MAP (Level_eval phi) ls
Proof
  Induct_on `ps` >- simp[] >>
  gen_tac >> strip_tac >> gen_tac >> Cases_on `ls` >> fs[] >>
  strip_tac >>
  `MAP (Level_substVal phi ps t) ps = MAP (Level_eval phi) t` by metis_tac[] >>
  simp[Level_substVal_def,Level_lookupLevel_def,ZIP_def] >>
  pop_assum (SUBST1_TAC o SYM) >>
  simp[MAP_EQ_f,Level_substVal_def,Level_lookupLevel_def] >> metis_tac[]
QED

(* Lean: Fragment.ListRel.exists  InstallRead1.lean:203 *)
Theorem ListRel_exists:
  (!a. MEM a l ==> ?b. R a b) ==> ?bs. ListRel R l bs
Proof
  Induct_on `l` >- (strip_tac >> qexists_tac `[]` >> simp[ListRel_def]) >>
  rw[] >> `?b. R h b` by metis_tac[] >>
  `?bs. ListRel R l bs` by metis_tac[] >>
  qexists_tac `b::bs` >> simp[ListRel_def]
QED

(* Lean: Fragment.IndSpec.idx_fits_of_mem_Fam  InstallRead1.lean:223 *)
Theorem IndSpec_idx_fits_of_mem_Fam:
  IndLib L ==>
  IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==>
  IndSpec_ContOk L SS M ls ps ==>
  (!j c. oEL j SS.toIndBase.ctors = SOME c ==>
    !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
      FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices
        (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx)) ==>
  !iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
    FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices iss
Proof
  rpt strip_tac >>
  `IndSpec_Inst L SS M ls (IndSpec_Fam L SS M ls ps) ps iss t` by
    metis_tac[IndSpec_mem_Fam] >>
  gvs[IndSpec_Inst_def] >> metis_tac[]
QED

Theorem ir1_mem_sep:
  SetLib L ==> (L.Mem x (L.sep A P) <=> L.Mem x A /\ P x)
Proof
  simp[SetLib_def]
QED

Theorem ir1_refl_sep:
  IndLib L ==>
  L.Mem x (IndSpec_reflBody L SS ls tele (L.sep A P)) ==>
  L.Mem x A /\ P x
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`SS`,`ls`,`tele`,`L.sep A P`]
    (mp_tac o REWRITE_RULE [SetLib_Sub_def])) IndSpec_reflBody_sub >>
  disch_then (qspec_then `x` mp_tac) >> simp[ir1_mem_sep,ir1_setlib]
QED

(* Lean: Fragment.IndSpec.motive_inhabited  InstallRead1.lean:236 *)
Theorem IndSpec_motive_inhabited:
  IndLib L ==>
  SS.nest = NONE ==> IndSpec_NoRecDep SS ==> IndSpec_DomsBounded L SS M ls ps ==>
  !m mins.
    (!j c. oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_MinorOk L SS M ls ps m mins j c) ==>
    (!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
             SetLib_IsTy L (appList L m (REVERSE iss ++ [t]))) ==>
    !iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
      ?v. L.Mem v (appList L m (REVERSE iss ++ [t]))
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[ir1_setlib] >>
  `IndSpec_ContOk L SS M ls ps` by metis_tac[IndSpec_contOk_of_plain] >>
  mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `M` |-> `M`, `ls` |-> `ls`, `ps` |-> `ps`]
    IndSpec_Fam_induction) >> simp[] >>
  disch_then (qspec_then `\ii z. ?v. L.Mem v (appList L m (REVERSE ii ++ [z]))` mp_tac) >>
  simp[] >> disch_then irule >> reverse conj_tac >- (first_assum ACCEPT_TAC) >>
  qx_genl_tac [`ii`,`z`] >> simp[IndSpec_Inst_def] >>
  disch_then (qx_choose_then `j` (qx_choose_then `c` (qx_choose_then `fs` strip_assume_tac))) >>
  gvs[] >>
  `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
    (mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `M` |-> `M`, `ls` |-> `ls`, `ps` |-> `ps`]
        IndSpec_FitsFields_of_sep) >> simp[] >>
     disch_then (qspecl_then
       [`\ii z. ?v. L.Mem v (appList L m (REVERSE ii ++ [z]))`, `c.fields`, `fs`] mp_tac) >> simp[]) >>
  `?ihs. ListRel (IndSpec_IhTyped L SS M ls ps m fs) (CtorSpec_recFields c) ihs` by
    (irule ListRel_exists >> rpt strip_tac >> PairCases_on `a` >>
     drule mem_recFields >> simp[] >> strip_tac >>
     `L.Mem (IndSpec_fieldVal L fs a0)
       (IndSpec_fieldSet L SS M ls
         (\ii. L.sep (IndSpec_Fam L SS M ls ps ii)
           (\z. ?v. L.Mem v (appList L m (REVERSE ii ++ [z]))))
         ps (IndSpec_earlier fs a0) a1)` by
       (irule IndSpec_FitsFields_get >> simp[] >> qexists_tac `c.fields` >> simp[]) >>
     reverse (Cases_on `a1` >> fs[Field_isRec_def,IndSpec_fieldSet_def]) >-
       (`UnivLib L` by fs[IndLib_def] >>
        qpat_x_assum `L.Mem (IndSpec_fieldVal _ _ _) _` mp_tac >>
        simp[UnivLib_not_mem_empty]) >>
     rename1 `oEL _ _ = SOME (Field_reflexive tele es)` >>
     rename1 `k < LENGTH c.fields` >>
     qabbrev_tac `rr = consList (IndSpec_earlier fs k) (envP L ps)` >>
     qabbrev_tac `GG = \ee. appList L m (REVERSE (IndSpec_idxVals L SS M ls ee es) ++
       [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) ee))])` >>
     `!ys. FitsVals L M (IndSpec_psi SS ls) rr tele ys ==>
        (?v. L.Mem v (GG (consList ys rr))) /\ SetLib_IsTy L (GG (consList ys rr))` by
       (rpt gen_tac >> strip_tac >>
        `LENGTH ys = LENGTH tele` by metis_tac[FitsVals_length] >>
        drule_all_then (assume_tac o BETA_RULE) appList_mem_of_piCtx >>
        drule_all ir1_refl_sep >> simp[Abbr`GG`,readEnv_consList] >>
        metis_tac[]) >>
     qexists_tac `lamCtx L M (IndSpec_psi SS ls) rr tele (\ee. @v. L.Mem v (GG ee))` >>
     simp[IndSpec_IhTyped_def,GSYM markerTheory.Abbrev_def] >>
     irule lamCtx_mem_piCtx >> simp[] >> metis_tac[SELECT_AX]) >>
  qexists_tac `appList L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs)` >>
  metis_tac[IndSpec_MinorOk_def]
QED
