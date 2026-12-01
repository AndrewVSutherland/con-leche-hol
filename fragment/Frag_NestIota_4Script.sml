Theory Frag_NestIota_4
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
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3

(* Lean: Fragment.IndSpec.wdFieldCtxK  NestIota.lean:727 *)
Theorem IndSpec_wdFieldCtxK:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' ps m1 m mins minsK rho. CtxWD L M' phi' (consList ps rho) (IndSpec_extrasN SS N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  (LENGTH minsK = NestInfo_nK N) ==>
  L.Mem m (interp L M' phi' (consList ps rho) (IndSpec_motiveTy SS)) ==>
  L.Mem m1 (interp L M' phi' (cons m (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==>
  FitsVals L M' phi' (consList [m1; m] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==>
  FitsVals L M' phi' (consList (mins ++ [m1; m]) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> CtxWD L M' phi' (consList ps rho) (IndSpec_fieldCtx SS
    (IndSpec_classCtor SS N c).fields)
Proof
  rpt strip_tac >>
  `FitsVals L M' phi' (consList ps rho)
    [IndSpec_motiveTy1 SS N; IndSpec_motiveTy SS] [m1;m]` by
      simp[FitsVals_def, consList_def] >>
  qpat_x_assum `CtxWD _ _ _ _ (IndSpec_extrasN _ _)` mp_tac >>
  simp[IndSpec_extrasN_def, APPEND_ASSOC] >>
  disch_tac >>
  drule_all IndSpec_CtxWD_append' >>
  strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  `CtxWD L M' phi' (consList [m1;m] (consList ps rho))
      (IndSpec_minorsCtxK SS N ++ IndSpec_minorsCtxN SS)` by first_assum ACCEPT_TAC >>
  qpat_x_assum `CtxWD _ _ _ _ (IndSpec_minorsCtxK _ _ ++ IndSpec_minorsCtxN _)`
    (fn th => mp_tac (MATCH_MP (MATCH_MP IndSpec_CtxWD_append' (ASSUME ``IndLib (L:'V lib)``)) th)) >>
  strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  `WellDenoted L M' phi'
    (consList (DROP (LENGTH N.K.ctors - j) minsK)
      (consList mins (consList [m1;m] (consList ps rho))))
    (IndSpec_minorTyK SS N c j)` by
    (mp_tac (Q.SPECL [`L`,`M'`,`phi'`,`IndSpec_minorTyK SS N`,`N.K.ctors`,`0`,
                      `consList mins (consList [m1;m] (consList ps rho))`,`minsK`]
        IndSpec_wd_ctxFrom)
     >> fs[IndSpec_minorsCtxK_eq, consList_append]
     >> disch_then (qspecl_then [`j`,`c`] mp_tac)
     >> simp[]) >>
  irule IndSpec_wdFieldCtx_of_minorTyK >> simp[] >>
  qexistsl_tac [`j`, `DROP (LENGTH N.K.ctors - j) minsK ++ mins ++ [m1;m]`] >>
  `j < LENGTH N.K.ctors` by fs[oEL_EQ_EL] >>
  simp[consList_append, LENGTH_DROP] >>
  fs[NestInfo_nK_def] >>
  decide_tac
QED

(* Lean: Fragment.IndSpec.wd_extrasN_of_recCtxN  NestIota.lean:763 *)
Theorem IndSpec_wd_extrasN_of_recCtxN:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' rho. CtxWD L M' phi' rho (IndSpec_recCtxN SS N) ==>
  !ps. FitsVals L M' phi' rho SS.toIndBase.params ps ==> CtxWD L M' phi' (consList ps rho) (IndSpec_extrasN SS
    N)
Proof
  rpt strip_tac >>
  `CtxWD L M' phi' rho
      (((IndSpec_famVars SS (IndSpec_oN SS N) :: IndSpec_indicesAt SS (IndSpec_oN SS N)) ++
        IndSpec_extrasN SS N) ++ SS.toIndBase.params)` by
    fs[IndSpec_recCtxN_def, APPEND_ASSOC] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  drule_all IndSpec_CtxWD_append' >> simp[]
QED

(* Lean: Fragment.IndSpec.wd_extrasN_of_rec1Ctx  NestIota.lean:771 *)
Theorem IndSpec_wd_extrasN_of_rec1Ctx:
  IndLib (L : 'V lib) ==>
  !SS N M' phi' rho. CtxWD L M' phi' rho (IndSpec_rec1Ctx SS N) ==>
  !ps. FitsVals L M' phi' rho SS.toIndBase.params ps ==> CtxWD L M' phi' (consList ps rho) (IndSpec_extrasN SS
    N)
Proof
  rpt strip_tac >>
  `CtxWD L M' phi' rho
      ((IndSpec_classTy SS N (IndSpec_oN SS N) :: IndSpec_extrasN SS N) ++ SS.toIndBase.params)` by
    fs[IndSpec_rec1Ctx_def] >>
  drule_all IndSpec_CtxWD_append' >> strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  fs[CtxWD_cons]
QED

Theorem ni4_positive_head:
  IndSpec_NestFacts L SS M ls N /\ MEM c N.K.ctors /\
  DROP n c.fields = f::rest ==>
  N.p < NestInfo_nPK N /\
  (case f of
    Field_ordinary A => A = Expr_bvar (NestInfo_memberVar N (LENGTH rest)) \/
       ~Expr_usesVar (NestInfo_memberVar N (LENGTH rest)) A
  | Field_reflexive tele es => tele = [] /\ es = []
  | Field_container => F)
Proof
  strip_tac >>
  `NestInfo_Positive N` by fs[IndSpec_NestFacts_def] >>
  conj_tac >- fs[NestInfo_Positive_def] >>
  mp_tac (Q.SPECL [`c`] (MATCH_MP (Q.SPEC `N` IndSpec_positive_field)
    (ASSUME ``NestInfo_Positive N``))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`f::rest`,`n`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`0`,`f`] mp_tac) >>
  Cases_on `f` >> simp[oEL_def] >> strip_tac >> simp[]
QED

Theorem ni4_ordinary_set:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\
  LENGTH N.args + 1 = NestInfo_nPK N /\
  LENGTH N.lsK = LENGTH N.K.lparams /\ IndSpec_Scoped (NestInfo_KS N) env /\
  IndSpec_z SS ls /\ MEM c N.K.ctors /\ DROP n c.fields = Field_ordinary A :: rest /\
  LENGTH vs = LENGTH rest /\ ~Expr_usesVar (NestInfo_memberVar N (LENGTH rest)) A ==>
  IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps vs
    (IndSpec_classField SS N (LENGTH rest) (Field_ordinary A)) =
  IndSpec_fieldSet L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
    (IndSpec_psK L SS M ls N ps X) vs (Field_ordinary A)
Proof
  strip_tac >>
  `~NestInfo_isMember N (LENGTH rest) (Field_ordinary A)` by
     metis_tac[IndSpec_isMember_false_of_usesVar] >>
  qpat_x_assum `IndLib _` (fn il => assume_tac il >>
    mp_tac (Q.SPECL [`SS`,`M`,`ls`,`N`,`env`] (MATCH_MP IndSpec_classFieldSet_eq_ordinary il))) >>
  ntac 4 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `c` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Field_ordinary A :: rest`,`n`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`0`,`A`] mp_tac) >>
  simp[oEL_def] >>
  disch_then (qspecl_then [`X`,`(\x. T)`,`ps`,`WW`,`vs`] mp_tac) >>
  simp[IndSpec_adm_true, IndSpec_classField_def, IndSpec_classFieldSet_def]
QED

Theorem ni4_member_KS:
  IndLib L /\ LENGTH N.args + 1 = NestInfo_nPK N /\ N.p < NestInfo_nPK N /\
  LENGTH vs = k ==>
  IndSpec_fieldSet L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
    (IndSpec_psK L SS M ls N ps X) vs (Field_ordinary (Expr_bvar (NestInfo_memberVar N k))) = X
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[IndSpec_fieldSet_def, interp_bvar, IndSpec_read_memberVar]
QED

Theorem ni4_member_class:
  IndLib L /\ LENGTH vs = k ==>
  IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps vs
    (IndSpec_classField SS N k (Field_ordinary (Expr_bvar (NestInfo_memberVar N k)))) =
  IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[IndSpec_classField_def, NestInfo_isMember_def, IndSpec_fieldSet_def,
       piCtx_nil, IndSpec_reflBody_def, IndSpec_idxVals_liftN, IndSpec_memberIdx_def]
QED

Theorem ni4_refl_KS:
  IndLib L ==>
  IndSpec_fieldSet L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
    (IndSpec_psK L SS M ls N ps X) vs (Field_reflexive [] []) = WW []
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[IndSpec_fieldSet_def, piCtx_nil, IndSpec_reflBody_def, IndSpec_idxVals_def]
QED

Theorem ni4_refl_class:
  IndLib L /\ IndSpec_NestFacts L SS M ls N /\ SS.nest = SOME N /\
  IndSpec_z SS ls /\ FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps vs
    (IndSpec_classField SS N k (Field_reflexive [] [])) =
  IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_psK L SS M ls N ps (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))) []
Proof
  strip_tac >>
  simp[IndSpec_classField_def, IndSpec_fieldSet_def, IndSpec_classSet_eq_Fam,
       IndSpec_Fam_mem_univ, IndSpec_adm_true]
QED

Theorem ni4_drop_suc:
  DROP n xs = f::rest ==> DROP (SUC n) xs = rest
Proof
  disch_tac >>
  `DROP 1 (DROP n xs) = DROP (1+n) xs` by simp[DROP_DROP_T] >>
  pop_assum mp_tac >> simp[DROP_1, ADD1, ADD_COMM]
QED

(* Lean: Fragment.IndSpec.FitsFields_classFields_of_KS  NestIota.lean:786 *)
Theorem IndSpec_FitsFields_classFields_of_KS:
  IndLib (L : 'V lib) ==>
  !env SS N M ls. IndSpec_NestFacts L SS M ls N ==>
  ((LENGTH N.args + 1) = NestInfo_nPK N) ==>
  (LENGTH N.lsK = LENGTH N.K.lparams) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (SS.nest = SOME N) ==>
  IndSpec_z SS ls ==>
  !c. MEM c N.K.ctors ==> !X ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> L.Mem X
    (L.univv (IndSpec_u0 SS ls)) ==> SetLib_Sub L X (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N
    ps)) ==> !WW. (!y. L.Mem y (WW []) ==> L.Mem y (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_psK L SS M ls N ps X) [])) ==> !fields n. (DROP n c.fields = fields) ==> !fs. IndSpec_FitsFields
    L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW (IndSpec_psK L SS M ls N ps X) fields fs ==>
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classFields SS N fields) fs
Proof
  rpt strip_tac >>
  qpat_x_assum `IndSpec_FitsFields _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `DROP _ _ = _` mp_tac >>
  qid_spec_tac `fs` >> qid_spec_tac `n` >> qid_spec_tac `fields` >>
  Induct_on `fields` >> rpt gen_tac >> Cases_on `fs` >>
  simp[IndSpec_classFields_def, IndSpec_FitsFields_def] >> strip_tac >> strip_tac >>
  conj_tac >- (metis_tac[ni4_drop_suc]) >>
  `LENGTH t = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  drule_all ni4_positive_head >> strip_tac >>
  Cases_on `h` >> fs[]
  >- (gvs[ni4_member_KS,ni4_member_class,SetLib_Sub_def] >> metis_tac[])
  >- (drule_all ni4_ordinary_set >> disch_then (fn th => fs[GSYM th]))
  >- (gvs[] >> qpat_x_assum `L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ _)` mp_tac >>
      simp[ni4_refl_KS, ni4_refl_class] >> strip_tac >>
      `L.Mem (IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps))
        (L.univv (IndSpec_u0 SS ls))` by simp[IndSpec_Fam_mem_univ] >>
      drule_all IndSpec_Fam_psK_mono >>
      simp[SetLib_Sub_def] >> metis_tac[])
QED

(* Lean: Fragment.IndSpec.KS_FitsFields_of_classFields  NestIota.lean:842 *)
Theorem IndSpec_KS_FitsFields_of_classFields:
  IndLib (L : 'V lib) ==>
  !env SS N M ls. IndSpec_NestFacts L SS M ls N ==>
  ((LENGTH N.args + 1) = NestInfo_nPK N) ==>
  (LENGTH N.lsK = LENGTH N.K.lparams) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (SS.nest = SOME N) ==>
  IndSpec_z SS ls ==>
  !c. MEM c N.K.ctors ==> !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !fields n.
    (DROP n c.fields = fields) ==> !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps
    (IndSpec_classFields SS N fields) fs ==> IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
    (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps (IndSpec_Fam L SS M ls
    ps (IndSpec_memberIdx L SS M ls N ps)))) (IndSpec_psK L SS M ls N ps (IndSpec_Fam L SS M ls ps
    (IndSpec_memberIdx L SS M ls N ps))) fields fs
Proof
  rpt strip_tac >>
  qpat_x_assum `IndSpec_FitsFields _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `DROP _ _ = _` mp_tac >>
  qid_spec_tac `fs` >> qid_spec_tac `n` >> qid_spec_tac `fields` >>
  Induct_on `fields` >> rpt gen_tac >> Cases_on `fs` >>
  simp[IndSpec_classFields_def, IndSpec_FitsFields_def] >> strip_tac >> strip_tac >>
  conj_tac >- (metis_tac[ni4_drop_suc]) >>
  `LENGTH t = LENGTH fields` by metis_tac[IndSpec_FitsFields_length, IndSpec_length_classFields] >>
  drule_all ni4_positive_head >> strip_tac >>
  Cases_on `h` >> fs[]
  >- gvs[ni4_member_KS,ni4_member_class]
  >- (drule_all ni4_ordinary_set >> disch_then (fn th => fs[GSYM th]))
  >- (gvs[] >> qpat_x_assum `L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ _)` mp_tac >>
      simp[ni4_refl_KS, ni4_refl_class])
QED

(* Lean: Fragment.IndSpec.pt_mem_classAt  NestIota.lean:897 *)
Theorem IndSpec_pt_mem_classAt:
  IndLib (L : 'V lib) ==>
  !env SS N M ls. IndSpec_NestFacts L SS M ls N ==>
  ((LENGTH N.args + 1) = NestInfo_nPK N) ==>
  (LENGTH N.lsK = LENGTH N.K.lparams) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  (SS.nest = SOME N) ==>
  IndSpec_z SS ls ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps
    ==> !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_classCtor SS N c).fields fs
    ==> L.Mem L.pt (IndSpec_classAt L SS M ls N ps)
Proof
  rpt strip_tac >>
  `MEM c N.K.ctors` by fs[oEL_EQ_EL, EL_MEM] >>
  qabbrev_tac `X = IndSpec_Fam L SS M ls ps (IndSpec_memberIdx L SS M ls N ps)` >>
  qabbrev_tac `ks = NestInfo_KS N` >>
  qabbrev_tac `lk = IndSpec_lsK SS ls N` >>
  qabbrev_tac `pk = IndSpec_psK L SS M ls N ps X` >>
  `IndSpec_z ks lk` by metis_tac[Abbr`ks`,Abbr`lk`,IndSpec_NestFacts_z_eq] >>
  `L.Mem X (L.univv (IndSpec_u0 SS ls))` by simp[Abbr`X`, IndSpec_Fam_mem_univ] >>
  `IndSpec_FitsFields L ks M lk (IndSpec_Fam L ks M lk pk) pk c.fields fs` by
    (unabbrev_all_tac >> fs[IndSpec_classCtor_def] >>
     irule IndSpec_KS_FitsFields_of_classFields >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qexistsl_tac [`c`,`0`] >> simp[])
     >- (qexists_tac `env` >> simp[])) >>
  `IndSpec_NoRecDep ks` by fs[Abbr`ks`,IndSpec_NestFacts_def] >>
  `IndSpec_DomsBounded L ks M lk pk` by metis_tac[Abbr`ks`,Abbr`lk`,Abbr`pk`, IndSpec_NestFacts_domsBoundedK] >>
  `IndSpec_ContOk L ks M lk pk` by metis_tac[Abbr`ks`,Abbr`lk`,IndSpec_NestFacts_contOkK] >>
  `oEL j ks.toIndBase.ctors = SOME c` by fs[Abbr`ks`, NestInfo_KS_def, IndBase_spec_def] >>
  `!rho. IndSpec_idxVals L ks M lk rho c.idx = []` by
    metis_tac[Abbr`ks`,Abbr`lk`,IndSpec_KS_idxVals] >>
  drule_all IndSpec_ctorVal_mem_Fam >>
  simp[IndSpec_ctorVal_def] >>
  `IndSpec_classAt L SS M ls N ps = IndSpec_Fam L ks M lk pk []` by
    simp[IndSpec_classAt_def, Abbr`ks`,Abbr`lk`,Abbr`pk`,Abbr`X`,
         IndSpec_classSet_eq_Fam, IndSpec_adm_true, IndSpec_Fam_mem_univ] >>
  simp[]
QED

(* Lean: Fragment.IndSpec.KS_ctorSet_eq_pt  NestIota.lean:920 *)
Theorem IndSpec_KS_ctorSet_eq_pt:
  IndLib (L : 'V lib) ==>
  !N M ls' j c. IndSpec_z (NestInfo_KS N) ls' ==> (IndSpec_ctorSet L (NestInfo_KS N) M ls' j c = L.pt)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  rw[IndSpec_ctorSet_def] >>
  irule lamCtx_eq_pt >>
  simp[IndSpec_ctorVal_def]
QED
