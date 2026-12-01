Theory Frag_NestClass_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2
  Frag_NestSem_3 Frag_NestSem_4 Frag_NestSem_5

(* Lean: Fragment.instE_consList'  NestClass.lean:45 *)
Theorem instE_consList':
  !vs k. LENGTH vs = k ==> !x rho. instE k x (consList vs rho) = consList vs (cons x rho)
Proof
  simp[instE_consList]
QED

(* Lean: Fragment.interp_instChainAt  NestClass.lean:48 *)
Theorem interp_instChainAt:
  SetLib L ==> !M phi d rho0 args e ys. LENGTH ys = d ==>
    interp L M phi (consList ys rho0) (Expr_instChainAt e args d) =
    interp L M phi (consList ys (consList (REVERSE (MAP (interp L M phi rho0) args)) rho0)) e
Proof
  strip_tac >> ntac 4 gen_tac >> Induct_on `args` >-
    simp[Expr_instChainAt_def,consList_nil] >>
  rpt strip_tac >> simp[Expr_instChainAt_cons] >>
  first_x_assum (qspecl_then [`Expr_inst e h (d + LENGTH args)`,`ys`] mp_tac) >>
  simp[] >> disch_then SUBST1_TAC >> simp[interp_inst] >>
  `LENGTH (ys ++ REVERSE (MAP (interp L M phi rho0) args)) = d + LENGTH args` by simp[] >>
  simp[GSYM consList_append] >>
  imp_res_tac shiftE_consList' >> imp_res_tac instE_consList' >>
  simp[REVERSE_APPEND,consList_append,consList_cons,consList_nil]
QED

(* Lean: Fragment.consList_cons_agree  NestClass.lean:104 *)
Theorem consList_cons_agree:
  !vs X Y rho i. i <> LENGTH vs ==> consList vs (cons X rho) i = consList vs (cons Y rho) i
Proof
  rpt strip_tac >> Cases_on `i < LENGTH vs` >-
    simp[consList_lt] >>
  `?j. i = SUC j + LENGTH vs` by
    (qexists_tac `i - LENGTH vs - 1` >> rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  pop_assum strip_assume_tac >> asm_rewrite_tac[consList_ge,cons_def]
QED

(* Lean: Fragment.IndSpec.argsBefore  NestClass.lean:124 *)
Definition IndSpec_argsBefore_def:
  IndSpec_argsBefore (L : 'V lib) SS M ls (N : NestInfo) ps =
    MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (TAKE N.p N.args)
End

(* Lean: Fragment.IndSpec.argsAfter  NestClass.lean:127 *)
Definition IndSpec_argsAfter_def:
  IndSpec_argsAfter (L : 'V lib) SS M ls (N : NestInfo) ps =
    MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP N.p N.args)
End

(* Lean: Fragment.IndSpec.envP_psK  NestClass.lean:130 *)
Theorem IndSpec_envP_psK:
  IndLib L ==> !SS M ls N ps X.
    envP L (IndSpec_psK L SS M ls N ps X) =
    consList (REVERSE (IndSpec_argsAfter L SS M ls N ps))
      (cons X (consList (REVERSE (IndSpec_argsBefore L SS M ls N ps)) (base L)))
Proof
  simp[envP_def,IndSpec_psK_def,IndSpec_classArgsV_def,
       IndSpec_argsAfter_def,IndSpec_argsBefore_def,REVERSE_APPEND,
       consList_append,consList_cons,consList_nil]
QED

(* Lean: Fragment.IndSpec.length_argsAfter  NestClass.lean:139 *)
Theorem IndSpec_length_argsAfter:
  IndLib L ==> !SS M ls N.
    LENGTH N.args + 1 = NestInfo_nPK N ==> N.p < NestInfo_nPK N ==> !ps.
    LENGTH (IndSpec_argsAfter L SS M ls N ps) = NestInfo_nPK N - 1 - N.p
Proof
  rpt strip_tac >> gvs[IndSpec_argsAfter_def]
QED

(* Lean: Fragment.IndSpec.read_memberVar  NestClass.lean:144 *)
Theorem IndSpec_read_memberVar:
  IndLib L ==> !SS M ls N.
    LENGTH N.args + 1 = NestInfo_nPK N ==> N.p < NestInfo_nPK N ==> !fs k.
    LENGTH fs = k ==> !ps X.
    consList fs (envP L (IndSpec_psK L SS M ls N ps X)) (NestInfo_memberVar N k) = X
Proof
  rpt strip_tac >> simp[IndSpec_envP_psK,GSYM consList_append] >>
  `LENGTH (fs ++ REVERSE (IndSpec_argsAfter L SS M ls N ps)) = NestInfo_memberVar N k`
    by (simp[IndSpec_length_argsAfter,NestInfo_memberVar_def] >> rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  qspec_then `fs ++ REVERSE (IndSpec_argsAfter L SS M ls N ps)`
    (fn th => mp_tac th) consList_ge >>
  disch_then (qspecl_then [`cons X (consList (REVERSE (IndSpec_argsBefore L SS M ls N ps)) (base L))`,`0`] mp_tac) >>
  simp[cons_def]
QED

(* Lean: Fragment.IndSpec.read_pfree  NestClass.lean:155 *)
Theorem IndSpec_read_pfree:
  IndLib L ==> !SS M ls N.
    LENGTH N.args + 1 = NestInfo_nPK N ==> N.p < NestInfo_nPK N ==> !fs k.
    LENGTH fs = k ==> !ps X Y A phi'.
    ~Expr_usesVar (NestInfo_memberVar N k) A ==>
    interp L M phi' (consList fs (envP L (IndSpec_psK L SS M ls N ps X))) A =
    interp L M phi' (consList fs (envP L (IndSpec_psK L SS M ls N ps Y))) A
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  simp[IndSpec_envP_psK,GSYM consList_append] >>
  irule interp_usesVar >> simp[] >> rpt strip_tac >>
  irule consList_cons_agree >>
  `LENGTH (fs ++ REVERSE (IndSpec_argsAfter L SS M ls N ps)) = NestInfo_memberVar N k`
    by (simp[IndSpec_length_argsAfter,NestInfo_memberVar_def] >> rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.classArgs_read  NestClass.lean:172 *)
Theorem IndSpec_classArgs_read:
  IndLib L ==> !SS M ls N ps.
    MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (IndSpec_classArgs SS N 0) =
    IndSpec_classArgsV L SS M ls N ps
      (interp L M (IndSpec_psi SS ls) (envP L ps)
        (IndSpec_famAt SS 0 (MAP (\x. Expr_liftN 0 x 0) N.idx)))
Proof
  rpt strip_tac >> `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  simp[IndSpec_classArgs_def,IndSpec_classArgsV_def,MAP_APPEND,MAP_MAP_o,
       o_DEF,interp_liftN,shiftE_zero_zero] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED

(* Lean: Fragment.IndSpec.positive_field  NestClass.lean:192 *)
Theorem IndSpec_positive_field:
  !N. NestInfo_Positive N ==> !c. MEM c N.K.ctors ==> !fields n.
    DROP n c.fields = fields ==> !i f. oEL i fields = SOME f ==>
    (case f of
       Field_ordinary A =>
         A = Expr_bvar (NestInfo_memberVar N (LENGTH fields - 1 - i)) \/
         (~Expr_usesVar (NestInfo_memberVar N (LENGTH fields - 1 - i)) A /\
          !i' f'. oEL i' fields = SOME f' ==> i < i' ==>
            NestInfo_isMember N (LENGTH fields - 1 - i') f' ==>
            ~Expr_usesVar (i' - i - 1) A)
     | Field_reflexive tele es => tele = [] /\ es = []
     | Field_container => F)
Proof
  rpt strip_tac >>
  `oEL (n + i) c.fields = SOME f` by metis_tac[oEL_DROP] >>
  `!j. LENGTH c.fields - 1 - (n + j) = LENGTH fields - 1 - j` by
    (qpat_x_assum `DROP n c.fields = fields` (fn th => REWRITE_TAC [GSYM th]) >>
     simp[LENGTH_DROP] >> numLib.ARITH_TAC) >>
  qpat_x_assum `NestInfo_Positive N` (strip_assume_tac o REWRITE_RULE [NestInfo_Positive_def]) >>
  qpat_x_assum `!cc. MEM cc N.K.ctors ==> _` (qspec_then `c` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!j ff. oEL j c.fields = SOME ff ==> _`
    (qspecl_then [`n+i`,`f`] mp_tac) >>
  asm_rewrite_tac[] >> Cases_on `f` >> simp[] >>
  strip_tac >> simp[] >> disj2_tac >> simp[] >> rpt strip_tac >>
  `oEL (n + i') c.fields = SOME f'` by metis_tac[oEL_DROP] >>
  `n + i < n + i'` by simp[] >>
  `n + i' - (n + i) - 1 = i' - i - 1` by numLib.ARITH_TAC >>
  qpat_x_assum `!j ff. oEL j c.fields = SOME ff ==> _` (qspecl_then [`n+i'`,`f'`] mp_tac) >>
  fs[] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.isMember_false_of_usesVar  NestClass.lean:226 *)
Theorem IndSpec_isMember_false_of_usesVar:
  !N k A. ~Expr_usesVar (NestInfo_memberVar N k) A ==> ~NestInfo_isMember N k (Field_ordinary A)
Proof
  rpt gen_tac >> Cases_on `A` >> simp[NestInfo_isMember_def,Expr_usesVar_def]
QED

(* Lean: Fragment.IndSpec.classFieldSet_eq_ordinary  NestClass.lean:236 *)
Theorem IndSpec_classFieldSet_eq_ordinary:
  IndLib L ==> !SS M ls N env.
    IndSpec_NestFacts L SS M ls N ==>
    LENGTH N.args + 1 = NestInfo_nPK N ==>
    LENGTH N.lsK = LENGTH N.K.lparams ==>
    IndSpec_Scoped (NestInfo_KS N) env ==>
    !c. MEM c N.K.ctors ==> !fields n. DROP n c.fields = fields ==>
    !i A. oEL i fields = SOME (Field_ordinary A) ==> !X Q ps WW fs.
    LENGTH fs = LENGTH fields - 1 - i ==>
    IndSpec_classFieldSet L SS M ls N X Q ps fs
      (IndSpec_classField SS N (LENGTH fields - 1 - i) (Field_ordinary A)) =
    IndSpec_fieldSet L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
      (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) fs (Field_ordinary A)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `NestInfo_Positive N` by fs[IndSpec_NestFacts_def] >>
  `N.p < NestInfo_nPK N` by fs[NestInfo_Positive_def] >>
  `A = Expr_bvar (NestInfo_memberVar N (LENGTH fields - 1 - i)) \/
   ~Expr_usesVar (NestInfo_memberVar N (LENGTH fields - 1 - i)) A` by
    (mp_tac (Q.SPEC `N` IndSpec_positive_field) >>
     impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspec_then `c` mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`fields`,`n`] mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`i`,`Field_ordinary A`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >-
    simp[IndSpec_classField_def,NestInfo_isMember_def,IndSpec_classFieldSet_def,
         IndSpec_fieldSet_def,interp_def,IndSpec_read_memberVar] >>
  `~NestInfo_isMember N (LENGTH fields - 1 - i) (Field_ordinary A)` by
    simp[IndSpec_isMember_false_of_usesVar] >>
  simp[IndSpec_classField_def,IndSpec_classFieldSet_def,IndSpec_fieldSet_def,
       interp_instChainAt,IndSpec_classArgs_read,interp_instL] >>
  `Expr_Scoped env N.K.lparams (NestInfo_nPK N + (LENGTH fields - 1 - i)) A` by
    (`oEL (n + i) c.fields = SOME (Field_ordinary A)` by metis_tac[oEL_DROP] >>
     `LENGTH c.fields - 1 - (n + i) = LENGTH fields - 1 - i`
       by (qpat_x_assum `DROP n c.fields = fields` (fn th => REWRITE_TAC [GSYM th]) >>
           simp[LENGTH_DROP] >> numLib.ARITH_TAC) >>
     `MEM c (NestInfo_KS N).toIndBase.ctors` by simp[NestInfo_KS_def,IndBase_spec_def] >>
     `IndSpec_fieldScoped (NestInfo_KS N) env (LENGTH c.fields - 1 - (n + i))
         (Field_ordinary A)` by metis_tac[IndSpec_Scoped_def] >>
     qpat_x_assum `IndSpec_fieldScoped _ _ _ _` mp_tac >>
     asm_rewrite_tac[IndSpec_fieldScoped_def,IndSpec_nP_def,NestInfo_KS_def,IndBase_spec_def,NestInfo_nPK_def] >> simp[]) >>
  qpat_x_assum `Expr_Scoped _ _ _ _` (strip_assume_tac o REWRITE_RULE [Expr_Scoped_def]) >>
  qabbrev_tac `R = interp L M (IndSpec_psi SS ls) (envP L ps)
      (IndSpec_famAt SS 0 (MAP (\x. Expr_liftN 0 x 0) N.idx))` >>
  qabbrev_tac `vs = REVERSE (IndSpec_classArgsV L SS M ls N ps R)` >>
  `interp L M (Level_substVal (IndSpec_psi SS ls) N.K.lparams N.lsK)
       (consList fs (consList vs (envP L ps))) A =
   interp L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N))
       (consList fs (consList vs (envP L ps))) A` by
    (irule interp_lparams >> simp[] >> qexists_tac `N.K.lparams` >>
     simp[IndSpec_psi_def,IndSpec_lsK_def,NestInfo_KS_def,IndBase_spec_def,valOf_map_eval]) >>
  asm_rewrite_tac[] >>
  `interp L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N))
       (consList fs (consList vs (envP L ps))) A =
   interp L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N))
       (consList fs (envP L (IndSpec_psK L SS M ls N ps R))) A` by
    (irule interp_closedAt >> simp[] >>
     qexists_tac `NestInfo_nPK N + (LENGTH fields - 1 - i)` >> simp[] >>
     `envP L (IndSpec_psK L SS M ls N ps R) = consList vs (base L)` by
       simp[envP_def,IndSpec_psK_def,Abbr`vs`] >>
     simp[GSYM consList_append] >> rpt strip_tac >>
     irule consList_agree_lt >>
     `LENGTH vs = NestInfo_nPK N` suffices_by
       (simp[] >> qpat_x_assum `i' < NestInfo_nPK N + _` mp_tac >> numLib.ARITH_TAC) >>
     `N.p <= LENGTH N.args` by
       (qpat_x_assum `LENGTH N.args + 1 = NestInfo_nPK N` mp_tac >>
        qpat_x_assum `N.p < NestInfo_nPK N` mp_tac >> numLib.ARITH_TAC) >>
     simp[Abbr`vs`,IndSpec_classArgsV_def] >>
     qpat_x_assum `LENGTH N.args + 1 = NestInfo_nPK N` mp_tac >>
     qpat_x_assum `N.p <= LENGTH N.args` mp_tac >> numLib.ARITH_TAC) >>
  asm_rewrite_tac[] >>
  irule IndSpec_read_pfree >> fs[]
QED

(* Lean: Fragment.IndSpec.classFieldSet_eq  NestClass.lean:293 *)
Theorem IndSpec_classFieldSet_eq:
  IndLib L ==> !SS M ls N env.
    IndSpec_NestFacts L SS M ls N ==>
    LENGTH N.args + 1 = NestInfo_nPK N ==>
    LENGTH N.lsK = LENGTH N.K.lparams ==>
    IndSpec_Scoped (NestInfo_KS N) env ==>
    !c. MEM c N.K.ctors ==> !fields n. DROP n c.fields = fields ==>
    !i f. oEL i fields = SOME f ==> !X Q ps.
    FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
    L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
    !WW. (!y. L.Mem y (WW []) <=>
      L.Mem y (IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
        (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) []) /\ Q y) ==>
    !fs. LENGTH fs = LENGTH fields - 1 - i ==>
    IndSpec_classFieldSet L SS M ls N X Q ps fs
      (IndSpec_classField SS N (LENGTH fields - 1 - i) f) =
    IndSpec_fieldSet L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
      (IndSpec_psK L SS M ls N ps (IndSpec_adm L SS ls X)) fs f
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `NestInfo_Positive N` by fs[IndSpec_NestFacts_def] >>
  Cases_on `f` >-
    (irule IndSpec_classFieldSet_eq_ordinary >> metis_tac[]) >>
  (mp_tac (Q.SPEC `N` IndSpec_positive_field) >>
   impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspec_then `c` mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`fields`,`n`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qspec_then `i` mp_tac) >>
   qpat_x_assum `oEL i fields = SOME _` (fn th =>
     assume_tac th >> disch_then (mp_tac o SPEC (rand (rhs (concl th))))) >>
   simp[]) >>
  strip_tac >> gvs[] >>
  simp[IndSpec_classField_def,IndSpec_classFieldSet_def,IndSpec_fieldSet_def,
       piCtx_nil,IndSpec_reflBody_def,IndSpec_idxVals_def] >>
  qpat_x_assum `SetLib L` (strip_assume_tac o REWRITE_RULE [SetLib_def]) >>
  qpat_x_assum `!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y` irule >>
  simp[IndSpec_classSet_eq_Fam]
QED
