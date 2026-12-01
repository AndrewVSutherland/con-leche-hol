Theory Frag_IndRec_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8

(* Lean: Fragment.IndSpec.Uniq  IndRec.lean:50 *)
Definition IndSpec_Uniq_def:
  IndSpec_Uniq L SS M ls <=>
    IndSpec_z SS ls ==>
    !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
      !iss x x'. IndSpec_Mem L SS M ls ps iss x ==>
        IndSpec_Mem L SS M ls ps iss x' ==> x = x'
End

(* Lean: Fragment.IndSpec.IhOk  IndRec.lean:58 *)
Definition IndSpec_IhOk_def:
  (IndSpec_IhOk L SS M ls R ps m mins fs (k, Field_reflexive tele es) ih <=>
    let env = consList (IndSpec_earlier fs k) (envP L ps) in
    ?g. ih = lamCtx L M (IndSpec_psi SS ls) env tele g /\
        !ys. FitsVals L M (IndSpec_psi SS ls) env tele ys ==>
          R ps m mins (IndSpec_idxVals L SS M ls (consList ys env) es)
            (appList L (IndSpec_fieldVal L fs k) (REVERSE ys)) (g (consList ys env))) /\
  (IndSpec_IhOk L SS M ls R ps m mins fs (k, Field_ordinary e) ih <=> F) /\
  (IndSpec_IhOk L SS M ls R ps m mins fs (k, Field_container) ih <=> F)
End

(* Lean: Fragment.IndSpec.rstep  IndRec.lean:73 *)
Definition IndSpec_rstep_def:
  IndSpec_rstep L SS M ls R ps m mins iss t v <=>
    ?j c fs ihs. oEL j SS.toIndBase.ctors = SOME c /\
      IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs /\
      iss = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx /\
      t = IndSpec_ctorVal L SS ls j fs /\
      ListRel (IndSpec_IhOk L SS M ls R ps m mins fs) (CtorSpec_recFields c) ihs /\
      v = appList L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs)
End

(* Lean: Fragment.IndSpec.rstepT  IndRec.lean:83 *)
Definition IndSpec_rstepT_def:
  IndSpec_rstepT L SS M ls R (ps,m,mins,iss,t,v) <=>
    IndSpec_rstep L SS M ls (\ps m mins iss x v. R (ps,m,mins,iss,x,v))
      ps m mins iss t v
End

(* Lean: Fragment.IndSpec.RecGraph  IndRec.lean:89 *)
Definition IndSpec_RecGraph_def:
  IndSpec_RecGraph L SS M ls ps m mins iss t v <=>
    Lfp (IndSpec_rstepT L SS M ls) (ps,m,mins,iss,t,v)
End

(* Lean: Fragment.IndSpec.IhOk_mono  IndRec.lean:94 *)
Theorem IndSpec_IhOk_mono:
  IndLib L ==>
  (!ps m mins iss x v. R ps m mins iss x v ==> R' ps m mins iss x v) ==>
  !ps m mins fs kf ih. IndSpec_IhOk L SS M ls R ps m mins fs kf ih ==>
    IndSpec_IhOk L SS M ls R' ps m mins fs kf ih
Proof
  rpt gen_tac >> strip_tac >> rpt strip_tac >> PairCases_on `kf` >>
  Cases_on `kf1` >> gvs[IndSpec_IhOk_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.rstepT_mono  IndRec.lean:104 *)
Theorem IndSpec_rstepT_mono:
  IndLib L ==> Mono (IndSpec_rstepT L SS M ls)
Proof
  rw[Mono_def] >> PairCases_on `a` >>
  fs[IndSpec_rstepT_def,IndSpec_rstep_def] >>
  qexistsl_tac [`j`,`c`,`fs`,`ihs`] >> simp[] >>
  qmatch_assum_abbrev_tac `ListRel RP _ _` >>
  qmatch_abbrev_tac `ListRel RQ _ _` >>
  irule (Q.INST [`R` |-> `RP`, `R'` |-> `RQ`] ListRel_mono) >> qexists_tac `RP` >> simp[] >>
  unabbrev_all_tac >> qx_genl_tac [`kf`,`ih`] >> PairCases_on `kf` >> Cases_on `kf1` >>
  rw[IndSpec_IhOk_def] >> qexists_tac `g` >> simp[] >> metis_tac[]
QED

Theorem IndRec_graph_eta:
  (\ps m mins iss t v. Lfp (IndSpec_rstepT L SS M ls) (ps,m,mins,iss,t,v)) =
  IndSpec_RecGraph L SS M ls
Proof
  simp[FUN_EQ_THM,IndSpec_RecGraph_def]
QED

(* Lean: Fragment.IndSpec.RecGraph_intro  IndRec.lean:111 *)
Theorem IndSpec_RecGraph_intro:
  IndLib L ==>
  IndSpec_rstep L SS M ls (IndSpec_RecGraph L SS M ls) ps m mins iss t v ==>
  IndSpec_RecGraph L SS M ls ps m mins iss t v
Proof
  strip_tac >> strip_tac >> rw[IndSpec_RecGraph_def] >>
  irule Lfp_closed >> simp[IndSpec_rstepT_mono,IndSpec_rstepT_def] >>
  simp[IndRec_graph_eta]
QED

(* Lean: Fragment.IndSpec.RecGraph_elim  IndRec.lean:116 *)
Theorem IndSpec_RecGraph_elim:
  IndLib L ==>
  IndSpec_RecGraph L SS M ls ps m mins iss t v ==>
  IndSpec_rstep L SS M ls (IndSpec_RecGraph L SS M ls) ps m mins iss t v
Proof
  strip_tac >> strip_tac >> fs[IndSpec_RecGraph_def] >>
  `Mono (IndSpec_rstepT L SS M ls)` by simp[IndSpec_rstepT_mono] >>
  drule_then (drule_then mp_tac) Lfp_unfold >>
  simp[IndSpec_rstepT_def,IndRec_graph_eta]
QED

(* Lean: Fragment.IndSpec.RecGraph_ind  IndRec.lean:121 *)
Theorem IndSpec_RecGraph_ind:
  IndLib L ==>
  (!ps m mins iss t v.
    IndSpec_rstep L SS M ls
      (\ps m mins iss t v. IndSpec_RecGraph L SS M ls ps m mins iss t v /\ P ps m mins iss t v)
      ps m mins iss t v ==> P ps m mins iss t v) ==>
  !ps m mins iss t v. IndSpec_RecGraph L SS M ls ps m mins iss t v ==>
    P ps m mins iss t v
Proof
  strip_tac >> disch_tac >>
  `Mono (IndSpec_rstepT L SS M ls)` by simp[IndSpec_rstepT_mono] >>
  drule_then (qspec_then `(\(ps,m,mins,iss,t,v). P ps m mins iss t v)` mp_tac) Lfp_induction >>
  simp[FORALL_PROD,IndSpec_rstepT_def] >>
  fs[IndSpec_RecGraph_def]
QED

(* Lean: Fragment.IndSpec.decode_unique  IndRec.lean:131 *)
Theorem IndSpec_decode_unique:
  IndLib L ==> IndSpec_Uniq L SS M ls ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  !iss j j' c c' fs fs'.
    oEL j SS.toIndBase.ctors = SOME c ==>
    oEL j' SS.toIndBase.ctors = SOME c' ==>
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c'.fields fs' ==>
    iss = IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx ==>
    iss = IndSpec_idxVals L SS M ls (consList fs' (envP L ps)) c'.idx ==>
    IndSpec_ctorVal L SS ls j fs = IndSpec_ctorVal L SS ls j' fs' ==>
    j = j' /\ fs = fs'
Proof
  rpt strip_tac >>
  `L.tag (IndSpec_tagOf SS j) (L.tuple (REVERSE fs)) =
   L.tag (IndSpec_tagOf SS j') (L.tuple (REVERSE fs'))` by
    (Cases_on `IndSpec_z SS ls` >| [
      `IndSpec_Mem L SS M ls ps iss (L.tag (IndSpec_tagOf SS j) (L.tuple (REVERSE fs)))` by
        (rewrite_tac[IndSpec_Mem_def] >> qexistsl_tac [`j`,`c`,`fs`] >> simp[] >> metis_tac[]) >>
     `IndSpec_Mem L SS M ls ps iss (L.tag (IndSpec_tagOf SS j') (L.tuple (REVERSE fs')))` by
       (rewrite_tac[IndSpec_Mem_def] >> qexistsl_tac [`j'`,`c'`,`fs'`] >> simp[] >> metis_tac[]) >>
     fs[IndSpec_Uniq_def] >> metis_tac[],
      fs[IndSpec_ctorVal_def]]) >>
  fs[IndLib_def] >>
  `IndSpec_tagOf SS j = IndSpec_tagOf SS j' /\ REVERSE fs = REVERSE fs'` by metis_tac[] >>
  fs[IndSpec_tagOf_def]
QED

Theorem IndRec_ListRel_unique:
  (!(a:num # Field) b b'. RR a b ==> RS a b' ==> b = b') ==>
  !l bs bs'. ListRel RR l bs ==> ListRel RS l bs' ==> bs = bs'
Proof
  MATCH_ACCEPT_TAC ListRel_unique
QED

(* Lean: Fragment.IndSpec.RecGraph_fun  IndRec.lean:155 *)
Theorem IndSpec_RecGraph_fun:
  IndLib L ==> IndSpec_Uniq L SS M ls ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  !m mins iss t v v'.
    IndSpec_RecGraph L SS M ls ps m mins iss t v ==>
    IndSpec_RecGraph L SS M ls ps m mins iss t v' ==> v = v'
Proof
  strip_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\ps m mins iss t v.
    FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
    !v'. IndSpec_RecGraph L SS M ls ps m mins iss t v' ==> v = v'`] IndSpec_RecGraph_ind)) >>
  simp[] >> impl_tac >- (
    rpt gen_tac >> rewrite_tac[IndSpec_rstep_def] >> rpt strip_tac >>
    drule_then drule IndSpec_RecGraph_elim >> rewrite_tac[IndSpec_rstep_def] >> strip_tac >>
    `j = j' /\ fs = fs'` by (irule IndSpec_decode_unique >> metis_tac[]) >>
    gvs[] >>
    `ihs = ihs'` suffices_by simp[] >>
    qmatch_assum_abbrev_tac `ListRel R1 _ ihs` >>
    qmatch_assum_abbrev_tac `ListRel R2 _ ihs'` >>
    irule IndRec_ListRel_unique >> qexistsl_tac [`R1`,`R2`,`CtorSpec_recFields c`] >> simp[] >>
    unabbrev_all_tac >>
    qx_genl_tac [`kf`,`ih`,`ih'`] >> PairCases_on `kf` >> Cases_on `kf1` >>
    rw[IndSpec_IhOk_def] >>
    `SetLib L` by fs[IndLib_def,UnivLib_def] >>
    irule lamCtx_congr >> simp[] >> rpt strip_tac >> metis_tac[]
  ) >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.recSem  IndRec.lean:181 *)
Definition IndSpec_recSem_def:
  IndSpec_recSem (L : 'V lib) SS M ls ps m mins iss t =
    if (?v. IndSpec_RecGraph L SS M ls ps m mins iss t v) then
      (@v. IndSpec_RecGraph L SS M ls ps m mins iss t v)
    else L.pt
End

(* Lean: Fragment.IndSpec.recSem_eq_of  IndRec.lean:188 *)
Theorem IndSpec_recSem_eq_of:
  IndLib L ==> IndSpec_Uniq L SS M ls ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  !m mins iss t v. IndSpec_RecGraph L SS M ls ps m mins iss t v ==>
    IndSpec_recSem L SS M ls ps m mins iss t = v
Proof
  rpt strip_tac >>
  `?w. IndSpec_RecGraph L SS M ls ps m mins iss t w` by metis_tac[] >>
  simp[IndSpec_recSem_def] >> SELECT_ELIM_TAC >> metis_tac[IndSpec_RecGraph_fun]
QED

(* Lean: Fragment.IndSpec.RecGraph_recSem  IndRec.lean:195 *)
Theorem IndSpec_RecGraph_recSem:
  IndLib L ==>
  (?v. IndSpec_RecGraph L SS M ls ps m mins iss t v) ==>
  IndSpec_RecGraph L SS M ls ps m mins iss t (IndSpec_recSem L SS M ls ps m mins iss t)
Proof
  strip_tac >> disch_tac >> simp[IndSpec_recSem_def] >>
  SELECT_ELIM_TAC >> simp[]
QED

(* Lean: Fragment.IndSpec.ihSem  IndRec.lean:202 *)
Definition IndSpec_ihSem_def:
  (IndSpec_ihSem (L : 'V lib) SS M ls ps m mins fs (k, Field_reflexive tele es) =
    let env = consList (IndSpec_earlier fs k) (envP L ps) in
    lamCtx L M (IndSpec_psi SS ls) env tele (\rho'.
      IndSpec_recSem L SS M ls ps m mins (IndSpec_idxVals L SS M ls rho' es)
        (appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))))) /\
  (IndSpec_ihSem L SS M ls ps m mins fs (k, Field_ordinary e) = L.pt) /\
  (IndSpec_ihSem L SS M ls ps m mins fs (k, Field_container) = L.pt)
End

Theorem IndRec_setlib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def,UnivLib_def]
QED

Theorem IndRec_sep:
  IndLib L ==> (L.Mem x (L.sep A P) <=> L.Mem x A /\ P x)
Proof
  disch_then (mp_tac o MATCH_MP IndRec_setlib) >> rw[SetLib_def]
QED

Theorem IndRec_rec_field:
  IndLib L ==> SS.nest = NONE ==>
  IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  MEM (k,f) (CtorSpec_recFields c) ==>
  ?tele es. f = Field_reflexive tele es /\
    !ys. FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs k) (envP L ps)) tele ys ==>
      L.Mem (appList L (IndSpec_fieldVal L fs k) (REVERSE ys))
        (WW (IndSpec_idxVals L SS M ls
          (consList ys (consList (IndSpec_earlier fs k) (envP L ps))) es))
Proof
  rpt strip_tac >> drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) mem_recFields >>
  qpat_x_assum `IndLib L` (fn lib =>
    qpat_x_assum `IndSpec_FitsFields _ _ _ _ _ _ _ _` (fn fit =>
      MAP_EVERY assume_tac [lib,fit] >>
      qspecl_then [`k`,`f`] mp_tac (MATCH_MP (MATCH_MP IndSpec_FitsFields_get lib) fit))) >>
  simp[] >> strip_tac >>
  Cases_on `f` >> gvs[Field_isRec_def,IndSpec_fieldSet_container_none] >| [
    fs[IndSpec_fieldSet_def] >> rpt strip_tac >>
    rename1 `FitsVals L M _ _ tele ys` >>
    rename1 `L.Mem _ (WW (IndSpec_idxVals L SS M ls _ es))` >>
    `SetLib L` by metis_tac[IndRec_setlib] >>
    drule_then (drule_all_then mp_tac) appList_mem_of_piCtx >> simp[] >>
    metis_tac[IndSpec_reflBody_sub,SetLib_Sub_def],
    metis_tac[UnivLib_not_mem_empty,IndLib_def]]
QED

Theorem IndRec_read:
  IndLib L ==> FitsVals L M phi rho Gamma vs ==>
  readEnv (LENGTH Gamma) (consList vs rho) = vs
Proof
  metis_tac[IndRec_setlib,FitsVals_length,readEnv_consList]
QED

Theorem IndRec_ih_map:
  IndLib L ==> SS.nest = NONE ==>
  IndSpec_FitsFields L SS M ls WW ps c.fields fs ==>
  (!iss t. L.Mem t (WW iss) ==> ?v. IndSpec_RecGraph L SS M ls ps m mins iss t v) ==>
  ListRel (IndSpec_IhOk L SS M ls (IndSpec_RecGraph L SS M ls) ps m mins fs)
    (CtorSpec_recFields c) (MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c))
Proof
  rpt strip_tac >> irule ListRel_map >> gen_tac >> PairCases_on `a` >> strip_tac >>
  drule_all IndRec_rec_field >> rpt strip_tac >> gvs[IndSpec_IhOk_def,IndSpec_ihSem_def] >>
  qexists_tac `\rho. IndSpec_recSem L SS M ls ps m mins (IndSpec_idxVals L SS M ls rho es)
    (appList L (IndSpec_fieldVal L fs a0) (REVERSE (readEnv (LENGTH tele) rho)))` >>
  simp[] >> rpt strip_tac >>
  imp_res_tac IndRec_read >> simp[] >>
  irule IndSpec_RecGraph_recSem >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.RecGraph_total  IndRec.lean:213 *)
Theorem IndSpec_RecGraph_total:
  IndLib L ==> SS.nest = NONE ==> IndSpec_NoRecDep SS ==>
  IndSpec_DomsBounded L SS M ls ps ==>
  !iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
    !m mins. ?v. IndSpec_RecGraph L SS M ls ps m mins iss t v
Proof
  rpt disch_tac >>
  `IndSpec_ContOk L SS M ls ps` by metis_tac[IndSpec_contOk_of_plain] >>
  mp_tac (BETA_RULE (Q.SPEC `\iss t. !m mins. ?v. IndSpec_RecGraph L SS M ls ps m mins iss t v`
    (UNDISCH (UNDISCH (UNDISCH (UNDISCH IndSpec_Fam_induction)))))) >>
  impl_tac >- (
    rw[IndSpec_Inst_def] >>
    qmatch_assum_abbrev_tac `IndSpec_FitsFields L SS M ls WW ps c.fields fs` >>
    `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
      (qunabbrev_tac `WW` >> metis_tac[IndSpec_FitsFields_of_sep]) >>
    ‘ListRel (IndSpec_IhOk L SS M ls (IndSpec_RecGraph L SS M ls) ps m mins fs)
      (CtorSpec_recFields c) (MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c))’ by
      (irule IndRec_ih_map >> simp[] >> qexists_tac `WW` >> simp[] >>
       unabbrev_all_tac >> simp[IndRec_sep]) >>
    qexists_tac `appList L (IndSpec_minorAt L SS mins j)
      (REVERSE fs ++ MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c))` >>
    irule IndSpec_RecGraph_intro >> simp[IndSpec_rstep_def] >>
    qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c)`] >> simp[]) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.IhOk_ihSem  IndRec.lean:253 *)
Theorem IndSpec_IhOk_ihSem:
  IndLib L ==> SS.nest = NONE ==> IndSpec_NoRecDep SS ==>
  IndSpec_DomsBounded L SS M ls ps ==>
  !c fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
  !m mins. ListRel (IndSpec_IhOk L SS M ls (IndSpec_RecGraph L SS M ls) ps m mins fs)
    (CtorSpec_recFields c) (MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c))
Proof
  rpt strip_tac >> irule IndRec_ih_map >> simp[] >>
  qexists_tac `IndSpec_Fam L SS M ls ps` >> simp[] >> metis_tac[IndSpec_RecGraph_total]
QED

(* Lean: Fragment.IndSpec.recSem_eq  IndRec.lean:280 *)
Theorem IndSpec_recSem_eq:
  IndLib L ==> SS.nest = NONE ==> IndSpec_NoRecDep SS ==>
  IndSpec_DomsBounded L SS M ls ps ==> IndSpec_Uniq L SS M ls ==>
  FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  !j c fs. oEL j SS.toIndBase.ctors = SOME c ==>
    IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
    !m mins. IndSpec_recSem L SS M ls ps m mins
      (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx) (IndSpec_ctorVal L SS ls j fs) =
      appList L (IndSpec_minorAt L SS mins j)
        (REVERSE fs ++ MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c))
Proof
  rpt strip_tac >> irule IndSpec_recSem_eq_of >> simp[] >>
  irule IndSpec_RecGraph_intro >> simp[IndSpec_rstep_def] >>
  qexistsl_tac [`j`,`c`,`fs`,`MAP (IndSpec_ihSem L SS M ls ps m mins fs) (CtorSpec_recFields c)`] >>
  simp[] >> metis_tac[IndSpec_IhOk_ihSem]
QED

(* Lean: Fragment.IndSpec.IhTyped  IndRec.lean:296 *)
Definition IndSpec_IhTyped_def:
  (IndSpec_IhTyped (L : 'V lib) SS M ls ps m fs (k, Field_reflexive tele es) ih <=>
    let env = consList (IndSpec_earlier fs k) (envP L ps) in
    L.Mem ih (piCtx L M (IndSpec_psi SS ls) env tele (\rho'.
      appList L m (REVERSE (IndSpec_idxVals L SS M ls rho' es) ++
        [appList L (IndSpec_fieldVal L fs k) (REVERSE (readEnv (LENGTH tele) rho'))])))) /\
  (IndSpec_IhTyped L SS M ls ps m fs (k, Field_ordinary e) ih <=> T) /\
  (IndSpec_IhTyped L SS M ls ps m fs (k, Field_container) ih <=> F)
End

(* Lean: Fragment.IndSpec.MinorOk  IndRec.lean:307 *)
Definition IndSpec_MinorOk_def:
  IndSpec_MinorOk (L : 'V lib) SS M ls ps m mins j (c : CtorSpec) <=>
    !fs. IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs ==>
    !ihs. ListRel (IndSpec_IhTyped L SS M ls ps m fs) (CtorSpec_recFields c) ihs ==>
      L.Mem (appList L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs))
        (appList L m (REVERSE (IndSpec_idxVals L SS M ls (consList fs (envP L ps)) c.idx) ++
          [IndSpec_ctorVal L SS ls j fs]))
End

(* Lean: Fragment.IndSpec.recSem_mem  IndRec.lean:316 *)
Theorem IndSpec_recSem_mem:
  IndLib L ==> SS.nest = NONE ==> IndSpec_NoRecDep SS ==>
  IndSpec_DomsBounded L SS M ls ps ==> IndSpec_Uniq L SS M ls ==>
  FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
  !m mins. (!j c. oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_MinorOk L SS M ls ps m mins j c) ==>
    (!iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
      SetLib_IsTy L (appList L m (REVERSE iss ++ [t]))) ==>
    !iss t. L.Mem t (IndSpec_Fam L SS M ls ps iss) ==>
      L.Mem (IndSpec_recSem L SS M ls ps m mins iss t) (appList L m (REVERSE iss ++ [t]))
Proof
  rpt (FIRST [gen_tac,disch_tac]) >>
  `IndSpec_ContOk L SS M ls ps` by metis_tac[IndSpec_contOk_of_plain] >>
  mp_tac (BETA_RULE (Q.SPEC `\iss t. L.Mem (IndSpec_recSem L SS M ls ps m mins iss t)
      (appList L m (REVERSE iss ++ [t]))`
    (UNDISCH (UNDISCH (UNDISCH (UNDISCH IndSpec_Fam_induction)))))) >>
  impl_tac >- (
    rw[IndSpec_Inst_def] >>
    qmatch_assum_abbrev_tac `IndSpec_FitsFields L SS M ls WW ps c.fields fs` >>
    `IndSpec_FitsFields L SS M ls (IndSpec_Fam L SS M ls ps) ps c.fields fs` by
      (qunabbrev_tac `WW` >> metis_tac[IndSpec_FitsFields_of_sep]) >>
    drule_all_then (Q.ISPECL_THEN [`m`,`mins`] (fn th => REWRITE_TAC [th])) IndSpec_recSem_eq >>
    `IndSpec_MinorOk L SS M ls ps m mins j c` by metis_tac[] >>
    qpat_x_assum `IndSpec_MinorOk _ _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [IndSpec_MinorOk_def]) >>
    disch_then (qspecl_then [`fs`] mp_tac) >> simp[] >> disch_then irule >>
    irule ListRel_map >> gen_tac >> PairCases_on `a` >> strip_tac >>
    `?tele es. a1 = Field_reflexive tele es /\
      !ys. FitsVals L M (IndSpec_psi SS ls) (consList (IndSpec_earlier fs a0) (envP L ps)) tele ys ==>
        L.Mem (appList L (IndSpec_fieldVal L fs a0) (REVERSE ys))
          (WW (IndSpec_idxVals L SS M ls
            (consList ys (consList (IndSpec_earlier fs a0) (envP L ps))) es))` by
      (irule IndRec_rec_field >> metis_tac[]) >>
    gvs[IndSpec_ihSem_def,IndSpec_IhTyped_def] >>
    irule lamCtx_mem_piCtx >> simp[IndRec_setlib] >>
    unabbrev_all_tac >> rpt strip_tac >>
    imp_res_tac IndRec_read >> simp[] >>
    first_x_assum (drule_then mp_tac) >> simp[IndRec_sep] >> metis_tac[]
  ) >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.recSet  IndRec.lean:394 *)
Definition IndSpec_recSet_def:
  IndSpec_recSet (L : 'V lib) SS M lsr =
    let psir = valOf (IndSpec_recLparams SS) lsr in
    let ls = MAP psir SS.toIndBase.lparams in
    lamCtx L (IndSpec_M2 L SS M) psir (base L)
      (IndSpec_famVars SS (IndSpec_n SS + 1) ::
        (IndSpec_indicesAt SS (IndSpec_n SS + 1) ++ IndSpec_minorsCtx SS ++
          [IndSpec_motiveTy SS] ++ SS.toIndBase.params))
      (\rho'. if IndSpec_qv SS psir then L.pt else
        IndSpec_recSem L SS M ls
          (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 rho'))
          (rho' (1 + IndSpec_nI SS + IndSpec_n SS))
          (readEnv (IndSpec_n SS) (shiftE (1 + IndSpec_nI SS) 0 rho'))
          (readEnv (IndSpec_nI SS) (shiftE 1 0 rho')) (rho' 0))
End

(* Lean: Fragment.IndSpec.M₃  IndRec.lean:410 *)
Definition IndSpec_M3_def:
  IndSpec_M3 L SS M n ls' =
    if n = SS.toIndBase.recName then IndSpec_recSet L SS M ls' else IndSpec_M2 L SS M n ls'
End
