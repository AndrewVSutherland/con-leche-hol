Theory Frag_NestRead_2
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
  Frag_InstallScope_4 Frag_InstallScope_5 Frag_NestRead_1

(* Lean: Fragment.Expr.consts_instChainAt_skip  NestRead.lean:242 *)
Theorem Expr_consts_instChainAt_skip:
  !args e d p. p < LENGTH args ==> ~Expr_usesVar (d + LENGTH args - 1 - p) e ==>
  !c. MEM c (Expr_consts (Expr_instChainAt e args d)) ==>
  MEM c (Expr_consts e) \/ (?i b. oEL i args = SOME b /\ i <> p /\ MEM c (Expr_consts b))
Proof
  Induct_on `args` >> simp[Expr_instChainAt_def] >>
  rpt gen_tac >> Cases_on `p` >> simp[]
  >- (rpt strip_tac >>
      `d + SUC (LENGTH args) - 1 = d + LENGTH args` by decide_tac >>
      `~Expr_usesVar (d + LENGTH args) e` by metis_tac[] >>
      drule Expr_consts_instChainAt >> strip_tac
      >- (disj1_tac >> metis_tac[Expr_inst_not_uses]) >>
      disj2_tac >> fs[MEM_EL] >>
      rename1 `j < LENGTH args` >> qexists_tac `SUC j` >>
      simp[oEL_def,oEL_EQ_EL] >> metis_tac[]) >>
  rpt strip_tac >> rename1 `n < LENGTH args` >>
  `d + SUC (LENGTH args) - (SUC n + 1) = d + LENGTH args - 1 - n` by decide_tac >>
  `d + LENGTH args - 1 - n < d + LENGTH args` by decide_tac >>
  `~Expr_usesVar (d + LENGTH args - 1 - n) (Expr_inst e h (d + LENGTH args))`
    by metis_tac[Expr_usesVar_inst_lt] >>
  qpat_x_assum `!e d p. _`
    (qspecl_then [`Expr_inst e h (d + LENGTH args)`,`d`,`n`] mp_tac) >>
  simp[] >> disch_then (qspec_then `c` mp_tac) >> simp[] >> strip_tac
  >- (drule Expr_consts_inst >> strip_tac >> simp[] >>
      disj2_tac >> qexistsl_tac [`0`,`h`] >> simp[oEL_def]) >>
  disj2_tac >> rename1 `oEL j args = SOME b` >>
  qexistsl_tac [`SUC j`,`b`] >> simp[oEL_def]
QED

(* Lean: Fragment.Expr.lparamsIn_instChainAt  NestRead.lean:270 *)
Theorem Expr_lparamsIn_instChainAt:
  !ps args e d. Expr_lparamsIn ps e ==> (!a. MEM a args ==> Expr_lparamsIn ps a) ==>
  Expr_lparamsIn ps (Expr_instChainAt e args d)
Proof
  gen_tac >> Induct_on `args` >> simp[Expr_instChainAt_def] >>
  metis_tac[Expr_lparamsIn_inst]
QED

(* Lean: Fragment.Level.paramsIn_lookupLevel  NestRead.lean:287 *)
Theorem Level_paramsIn_lookupLevel:
  !ps qs ls. (!l. MEM l ls ==> Level_paramsIn qs l) ==> LENGTH ls = LENGTH ps ==>
  !n. MEM n ps ==> Level_paramsIn qs (Level_lookupLevel ps ls n)
Proof
  simp[Level_lookupLevel_def] >> Induct_on `ps` >> simp[] >>
  gen_tac >> gen_tac >> Cases_on `ls` >> simp[ZIP_def,ALOOKUP_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  Cases_on `n = h` >> gvs[] >> metis_tac[]
QED

(* Lean: Fragment.Level.paramsIn_subst  NestRead.lean:306 *)
Theorem Level_paramsIn_subst:
  !ps qs ls. (!l. MEM l ls ==> Level_paramsIn qs l) ==> LENGTH ls = LENGTH ps ==>
  !l. Level_paramsIn ps l ==> Level_paramsIn qs (Level_subst ps ls l)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct_on `l` >> simp[Level_paramsIn_def,Level_subst_def] >>
  metis_tac[Level_paramsIn_lookupLevel]
QED

(* Lean: Fragment.Expr.lparamsIn_instL  NestRead.lean:325 *)
Theorem Expr_lparamsIn_instL:
  !ps qs ls. (!l. MEM l ls ==> Level_paramsIn qs l) ==> LENGTH ls = LENGTH ps ==>
  !e. Expr_lparamsIn ps e ==> Expr_lparamsIn qs (Expr_instL ps ls e)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct_on `e` >> simp[Expr_lparamsIn_def,Expr_instL_def,EVERY_MEM,MEM_MAP] >>
  metis_tac[Level_paramsIn_subst]
QED

(* Lean: Fragment.IndSpec.length_classArgs  NestRead.lean:366 *)
Theorem IndSpec_length_classArgs:
  !SS N. LENGTH N.args + 1 = NestInfo_nPK N ==> N.p < NestInfo_nPK N ==>
  !oo. LENGTH (IndSpec_classArgs SS N oo) = NestInfo_nPK N
Proof
  simp[IndSpec_classArgs_def,LENGTH_TAKE_EQ,LENGTH_DROP] >> decide_tac
QED

(* Lean: Fragment.IndSpec.classArgs_getElem?_ne  NestRead.lean:372 *)
Theorem IndSpec_classArgs_getElemQ_ne:
  !SS N. LENGTH N.args + 1 = NestInfo_nPK N ==> N.p < NestInfo_nPK N ==>
  !oo i. i < NestInfo_nPK N ==> i <> N.p ==>
  ?a. MEM a N.args /\ oEL i (IndSpec_classArgs SS N oo) = SOME (Expr_liftN oo a 0)
Proof
  rpt strip_tac >>
  `N.p <= LENGTH N.args` by decide_tac >>
  simp[IndSpec_classArgs_def,oEL_EQ_EL,LENGTH_TAKE_EQ,LENGTH_DROP,EL_APPEND_EQN] >>
  `LENGTH N.args + 1 - N.p + N.p = NestInfo_nPK N` by decide_tac >>
  `N.p + (SUC (LENGTH N.args - N.p)) = NestInfo_nPK N` by decide_tac >>
  Cases_on `i < N.p` >> simp[]
  >- (`i < LENGTH N.args` by decide_tac >> qexists_tac `EL i N.args` >>
      simp[EL_MAP,LENGTH_TAKE_EQ,EL_TAKE] >> metis_tac[MEM_EL]) >>
  `N.p < i /\ i - N.p = SUC (i - N.p - 1) /\ i - N.p - 1 < LENGTH N.args - N.p /\
    i - 1 < LENGTH N.args /\ N.p + (i - N.p - 1) = i - 1` by decide_tac >>
  qexists_tac `EL (i - 1) N.args` >>
  simp[EL_MAP,LENGTH_DROP,EL_DROP] >> metis_tac[MEM_EL]
QED

(* Lean: Fragment.IndSpec.classArgs_closedAt  NestRead.lean:394 *)
Theorem IndSpec_classArgs_closedAt:
  !SS env N. IndSpec_Scoped SS env ==> SS.nest = SOME N ==>
  !oo a. MEM a (IndSpec_classArgs SS N oo) ==> Expr_closedAt (IndSpec_nP SS + oo) a
Proof
  rpt strip_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  qpat_x_assum `IndSpec_NestScoped SS env`
    (qspec_then `N` mp_tac o REWRITE_RULE [IndSpec_NestScoped_def]) >>
  simp[] >> strip_tac >>
  `!e. Expr_closedAt (IndSpec_nP SS) e ==>
       Expr_closedAt (IndSpec_nP SS + oo) (Expr_liftN oo e 0)`
    by simp[Expr_closedAt_liftN] >>
  qpat_x_assum `MEM a (IndSpec_classArgs SS N oo)` mp_tac >>
  simp[IndSpec_classArgs_def,MEM_MAP] >> strip_tac >> gvs[]
  >- metis_tac[MEM_TAKE,Expr_Scoped_def]
  >- (simp[IndSpec_famAt_def] >> irule Expr_closedAt_mkAppN >>
      simp[Expr_closedAt_def,MEM_MAP] >> rpt strip_tac >> gvs[]
      >- (qspecl_then [`IndSpec_nP SS + oo`,`oo`,`IndSpec_nP SS`] mp_tac
          Expr_closedAt_varsAt >> simp[ADD_COMM]) >>
      metis_tac[Expr_Scoped_def]) >>
  metis_tac[MEM_DROP_IMP,Expr_Scoped_def]
QED

(* Lean: Fragment.IndSpec.classArgs_lparamsIn'  NestRead.lean:411 *)
Theorem IndSpec_classArgs_lparamsIn':
  !SS env N. IndSpec_Scoped SS env ==> SS.nest = SOME N ==>
  !oo a. MEM a (IndSpec_classArgs SS N oo) ==> Expr_lparamsIn SS.toIndBase.lparams a
Proof
  metis_tac[IndSpec_lparamsIn_classArgs]
QED

(* Lean: Fragment.IndSpec.classField_scoped  NestRead.lean:416 *)
Theorem IndSpec_classField_scoped:
  !SS env N. IndSpec_Scoped SS env ==> SS.nest = SOME N ==> IndSpec_Scoped (NestInfo_KS N) env ==>
  !c. MEM c N.K.ctors ==> !i f. oEL i c.fields = SOME f ==>
  IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i)
    (IndSpec_classField SS N (LENGTH c.fields - 1 - i) f)
Proof
  rpt strip_tac >>
  `IndSpec_NestScoped SS env` by fs[IndSpec_Scoped_def] >>
  qpat_x_assum `IndSpec_NestScoped SS env`
    (qspec_then `N` mp_tac o REWRITE_RULE [IndSpec_NestScoped_def]) >>
  simp[] >> strip_tac >>
  `N.p < NestInfo_nPK N` by fs[NestInfo_Positive_def] >>
  `IndSpec_fieldScoped (NestInfo_KS N) env (LENGTH c.fields - (i + 1)) f`
    by metis_tac[] >>
  qabbrev_tac `k = LENGTH c.fields - (i + 1)` >>
  qspec_then `N` mp_tac IndSpec_positive_field >> simp[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`0`,`i`,`f`] mp_tac) >> simp[] >>
  qpat_x_assum `Abbrev (k = _)` (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `f` >> simp[IndSpec_classField_def,IndSpec_fieldScoped_def] >> strip_tac
  >- (gvs[NestInfo_isMember_def,IndSpec_fieldScoped_def,MEM_MAP,oEL_def] >>
      rw[] >> gvs[] >> rename1 `MEM x N.idx` >>
      qpat_x_assum `!e. MEM e N.idx ==> _` (qspec_then `x` mp_tac) >>
      simp[Expr_Scoped_def,Expr_consts_liftN,Expr_lparamsIn_liftN] >>
      strip_tac >> simp[] >>
      `Expr_closedAt (IndSpec_nP SS + k) (Expr_liftN k x 0)`
        by (irule Expr_closedAt_liftN >> simp[]) >>
      `k + IndSpec_nP SS = IndSpec_nP SS + k` by decide_tac >>
      ASM_REWRITE_TAC[])
  >- (rename1 `Field_ordinary A` >>
    `~NestInfo_isMember N k (Field_ordinary A)` by metis_tac[IndSpec_isMember_false_of_usesVar] >>
    `Expr_Scoped env N.K.lparams (NestInfo_nPK N + k) A`
      by fs[IndSpec_fieldScoped_def,NestInfo_KS_def,IndBase_spec_def,IndSpec_nP_def,NestInfo_nPK_def] >>
    `LENGTH (IndSpec_classArgs SS N 0) = NestInfo_nPK N` by metis_tac[IndSpec_length_classArgs] >>
    simp[IndSpec_classField_def,IndSpec_fieldScoped_def,Expr_Scoped_def] >>
    rpt conj_tac
    >- (`NestInfo_nPK N + k <= k + NestInfo_nPK N + IndSpec_nP SS` by decide_tac >>
        `Expr_closedAt (NestInfo_nPK N + k) A` by fs[Expr_Scoped_def] >>
        `Expr_closedAt (k + NestInfo_nPK N + IndSpec_nP SS) A`
          by metis_tac[Expr_closedAt_mono] >>
        `!a. MEM a (IndSpec_classArgs SS N 0) ==> Expr_closedAt (IndSpec_nP SS) a`
          by (qspecl_then [`SS`,`env`,`N`] mp_tac IndSpec_classArgs_closedAt >>
              simp[] >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
        qspecl_then [`IndSpec_classArgs SS N 0`,`Expr_instL N.K.lparams N.lsK A`,
                     `k`,`IndSpec_nP SS`] mp_tac Expr_closedAt_instChainAt >>
        simp[Expr_closedAt_instL] >> fs[])
    >- (rpt strip_tac >> rename1 `MEM d (Expr_consts (Expr_instChainAt _ _ _))` >>
        qspecl_then [`IndSpec_classArgs SS N 0`,`Expr_instL N.K.lparams N.lsK A`,
                     `k`,`N.p`] mp_tac Expr_consts_instChainAt_skip >>
        simp[Expr_usesVar_instL,GSYM NestInfo_memberVar_def] >>
        disch_then (qspec_then `d` mp_tac) >> simp[Expr_consts_instL] >> strip_tac
        >- metis_tac[Expr_Scoped_def] >>
        rename1 `oEL j (IndSpec_classArgs SS N 0) = SOME b` >>
        `j < NestInfo_nPK N` by fs[oEL_EQ_EL] >>
        qspecl_then [`SS`,`N`] mp_tac IndSpec_classArgs_getElemQ_ne >> simp[] >>
        disch_then (qspecl_then [`0`,`j`] mp_tac) >> simp[] >> strip_tac >>
        gvs[Expr_consts_liftN] >> metis_tac[Expr_Scoped_def]) >>
    `Expr_lparamsIn N.K.lparams A` by fs[Expr_Scoped_def] >>
    `Expr_lparamsIn SS.toIndBase.lparams (Expr_instL N.K.lparams N.lsK A)` by
      (qspecl_then [`N.K.lparams`,`SS.toIndBase.lparams`,`N.lsK`] mp_tac
         Expr_lparamsIn_instL >> simp[]) >>
    `!a. MEM a (IndSpec_classArgs SS N 0) ==> Expr_lparamsIn SS.toIndBase.lparams a`
      by (qspecl_then [`SS`,`env`,`N`] mp_tac IndSpec_classArgs_lparamsIn' >>
          simp[] >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
    qspecl_then [`SS.toIndBase.lparams`,`IndSpec_classArgs SS N 0`,
                 `Expr_instL N.K.lparams N.lsK A`,`k`] mp_tac Expr_lparamsIn_instChainAt >>
    simp[])
QED

(* Lean: Fragment.IndSpec.classCtor_fieldScoped  NestRead.lean:467 *)
Theorem IndSpec_classCtor_fieldScoped:
  !SS env N. IndSpec_Scoped SS env ==> SS.nest = SOME N ==> IndSpec_Scoped (NestInfo_KS N) env ==>
  !c. MEM c N.K.ctors ==> !i f. oEL i (IndSpec_classCtor SS N c).fields = SOME f ==>
  IndSpec_fieldScoped SS env (LENGTH (IndSpec_classCtor SS N c).fields - 1 - i) f
Proof
  simp[IndSpec_classCtor_def,IndSpec_length_classFields,IndSpec_classFields_getElemQ] >>
  rpt strip_tac >> gvs[OPTION_MAP_EQ_SOME] >>
  rename1 `oEL i c.fields = SOME ff` >>
  qspecl_then [`SS`,`env`,`N`] mp_tac IndSpec_classField_scoped >> simp[] >>
  disch_then (qspec_then `c` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`i`,`ff`] mp_tac) >> simp[]
QED

(* Lean: Fragment.IndSpec.recSetN  NestRead.lean:486 *)
Definition IndSpec_recSetN_def:
  IndSpec_recSetN (L : 'V lib) SS M N lsr =
    let psir = valOf (IndSpec_recLparams SS) lsr in
    let ls = MAP psir SS.toIndBase.lparams in
    lamCtx L (IndSpec_M2 L SS M) psir (base L) (IndSpec_recCtxN SS N) (\rho'.
      if IndSpec_qv SS psir then L.pt else
      IndSpec_recSemN L SS M ls N (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_nI SS + IndSpec_oN SS N) 0 rho'))
        <| m := rho' (IndSpec_nI SS + IndSpec_oN SS N); m1 := rho' (IndSpec_nI SS + IndSpec_oN SS N - 1);
           mins := readEnv (IndSpec_n SS) (shiftE (1 + IndSpec_nI SS + NestInfo_nK N) 0 rho');
           minsK := readEnv (NestInfo_nK N) (shiftE (1 + IndSpec_nI SS) 0 rho') |>
        (readEnv (IndSpec_nI SS) (shiftE 1 0 rho')) (rho' 0))
End

(* Lean: Fragment.IndSpec.rec1Set  NestRead.lean:498 *)
Definition IndSpec_rec1Set_def:
  IndSpec_rec1Set (L : 'V lib) SS M N lsr =
    let psir = valOf (IndSpec_recLparams SS) lsr in
    let ls = MAP psir SS.toIndBase.lparams in
    lamCtx L (IndSpec_M2 L SS M) psir (base L) (IndSpec_rec1Ctx SS N) (\rho'.
      if IndSpec_qv SS psir then L.pt else
      IndSpec_rec1Sem L SS M ls N (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_oN SS N) 0 rho'))
        <| m := rho' (IndSpec_oN SS N); m1 := rho' (IndSpec_oN SS N - 1);
           mins := readEnv (IndSpec_n SS) (shiftE (1 + NestInfo_nK N) 0 rho');
           minsK := readEnv (NestInfo_nK N) (shiftE 1 0 rho') |>
        (rho' 0))
End

(* Lean: Fragment.IndSpec.M₃N  NestRead.lean:510 *)
Definition IndSpec_M3N_def:
  IndSpec_M3N (L : 'V lib) SS M N = (\n ls'.
    if n = N.aux then IndSpec_rec1Set L SS M N ls'
    else if n = SS.toIndBase.recName then IndSpec_recSetN L SS M N ls'
    else IndSpec_M2 L SS M n ls')
End

(* Lean: Fragment.IndSpec.getD_append_two  NestRead.lean:533 *)
Theorem IndSpec_getD_append_two:
  !(L : 'V lib) vs a b. IndLib L ==>
  List_getD (vs ++ [a; b]) (LENGTH vs) L.pt = a /\
  List_getD (vs ++ [a; b]) (LENGTH vs + 1) L.pt = b
Proof
  simp[List_getD_def,oEL_THM,EL_APPEND_EQN,Option_getD_def]
QED

(* Lean: Fragment.IndSpec.exists_split  NestRead.lean:541 *)
Theorem IndSpec_exists_split:
  !(ll : 'V list) a. a <= LENGTH ll ==> ?l1 l2. ll = l1 ++ l2 /\ LENGTH l1 = a
Proof
  rpt strip_tac >> qexistsl_tac [`TAKE a ll`,`DROP a ll`] >>
  simp[TAKE_DROP,LENGTH_TAKE_EQ]
QED

(* Lean: Fragment.IndSpec.ListRel_iff  NestRead.lean:546 *)
Theorem IndSpec_ListRel_iff:
  !(R : 'a -> 'b -> bool) R'. (!a b. R a b <=> R' a b) ==>
  !ll ll'. (ListRel R ll ll' <=> ListRel R' ll ll')
Proof
  rpt strip_tac >> eq_tac >> match_mp_tac ListRel_mono >> simp[]
QED
