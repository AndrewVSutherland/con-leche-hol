Theory Frag_Hygiene_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_WellDenoted_1
  Frag_Hygiene_1 Frag_Hygiene_2

(* Lean: Fragment.Expr.lparamsIn_mkAppN  Hygiene.lean:411 *)
Theorem Expr_lparamsIn_mkAppN:
  !ps f args. Expr_lparamsIn ps f ==>
              (!a. MEM a args ==> Expr_lparamsIn ps a) ==>
              Expr_lparamsIn ps (Expr_mkAppN f args)
Proof
  rpt gen_tac >> map_every qid_spec_tac [`f`,`args`] >> Induct
  >- simp[Expr_mkAppN_def, FOLDL] >>
  rw[Expr_mkAppN_def, FOLDL, MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
  qpat_x_assum `!ff. Expr_lparamsIn ps ff ==> _`
    (irule o REWRITE_RULE [Expr_mkAppN_def]) >>
  simp[Expr_lparamsIn_def]
QED

(* Lean: Fragment.cons_congr_lt  Hygiene.lean:446 *)
Theorem cons_congr_lt:
  !k (rho : num -> 'V) rho'. (!i. i < k ==> rho i = rho' i) ==>
    !x i. i < k + 1 ==> cons x rho i = cons x rho' i
Proof
  rpt strip_tac >> Cases_on `i` >> fs[cons_def, ADD1]
QED

(* Lean: Fragment.cons_congr_succ  Hygiene.lean:453 *)
Theorem cons_congr_succ:
  !p (rho : num -> 'V) rho'. (!i. p (i + 1) ==> rho i = rho' i) ==>
    !x i. p i ==> cons x rho i = cons x rho' i
Proof
  rpt strip_tac >> Cases_on `i` >> fs[cons_def, ADD1]
QED

(* Lean: Fragment.interp_closedAt  Hygiene.lean:464 *)
Theorem interp_closedAt:
  !(L : 'V lib) M phi k e. SetLib L ==> Expr_closedAt k e ==>
    !rho rho'. (!i. i < k ==> rho i = rho' i) ==>
      interp L M phi rho e = interp L M phi rho' e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `k` >> qid_spec_tac `e` >>
  Induct_on `e` >>
  rw[Expr_closedAt_def, interp_bvar, interp_sort, interp_const,
     interp_app, interp_lam, interp_pi, interp_letE]
  >| (let
    fun ih tm bound = qpat_x_assum tm irule >> qexists_tac bound >> simp[] >>
      drule cons_congr_lt >> simp[]
    val head = AP_TERM_TAC >> ih `!k. Expr_closedAt k e ==> _` `k`
    val binder = MK_COMB_TAC >| [head,
      rw[FUN_EQ_THM] >> ih `!k. Expr_closedAt k e' ==> _` `k + 1`]
    in [MK_COMB_TAC >| [head, ih `!k. Expr_closedAt k e' ==> _` `k`],
         binder, binder,
         (sg `interp L M phi rho e' = interp L M phi rho' e'` >|
          [ih `!k. Expr_closedAt k e' ==> _` `k`,
           simp[] >> ih `!k. Expr_closedAt k e'' ==> _` `k + 1`])]
    end)
QED

(* Lean: Fragment.interp_usesVar  Hygiene.lean:524 *)
Theorem interp_usesVar:
  !(L : 'V lib) M phi e rho rho'. SetLib L ==>
    (!i. Expr_usesVar i e ==> rho i = rho' i) ==>
    interp L M phi rho e = interp L M phi rho' e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `rho'` >> qid_spec_tac `rho` >>
  qid_spec_tac `e` >> Induct >>
  rw[Expr_usesVar_def, DISJ_IMP_THM, FORALL_AND_THM,
     interp_bvar, interp_sort, interp_const, interp_app, interp_lam, interp_pi, interp_letE]
  >| (let
    fun ih tm = qpat_x_assum tm irule >> simp[]
    val head = AP_TERM_TAC >> ih `!r rr. (!i. Expr_usesVar i e ==> _) ==> _`
    fun body tm = ih tm >> rpt strip_tac >> Cases_on `i` >> fs[cons_def, ADD1]
    val binder = MK_COMB_TAC >| [head,
      rw[FUN_EQ_THM] >> body `!r rr. (!i. Expr_usesVar i e' ==> _) ==> _`]
    in [MK_COMB_TAC >| [head, ih `!r rr. (!i. Expr_usesVar i e' ==> _) ==> _`],
         binder, binder,
         (sg `interp L M phi rho e' = interp L M phi rho' e'` >|
          [ih `!r rr. (!i. Expr_usesVar i e' ==> _) ==> _`,
           simp[] >> body `!r rr. (!i. Expr_usesVar i e'' ==> _) ==> _`])]
    end)
QED

(* Lean: Fragment.interp_consts  Hygiene.lean:583 *)
Theorem interp_consts:
  !(L : 'V lib) M M' phi e. SetLib L ==>
    (!c. MEM c (Expr_consts e) ==> !ls. M c ls = M' c ls) ==>
    !rho. interp L M phi rho e = interp L M' phi rho e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `e` >> Induct >>
  rw[Expr_consts_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM,
     interp_bvar, interp_sort, interp_const, interp_app, interp_lam, interp_pi, interp_letE]
  >| (let
    fun ih tm = qpat_x_assum tm irule >> simp[]
    val head = AP_TERM_TAC >> ih `(!c. MEM c (Expr_consts e) ==> _) ==> _`
    val binder = MK_COMB_TAC >| [head,
      rw[FUN_EQ_THM] >> ih `(!c. MEM c (Expr_consts e') ==> _) ==> _`]
    in [MK_COMB_TAC >| [head, ih `(!c. MEM c (Expr_consts e') ==> _) ==> _`],
         binder, binder,
         (sg `interp L M phi rho e' = interp L M' phi rho e'` >|
          [ih `(!c. MEM c (Expr_consts e') ==> _) ==> _`,
           simp[] >> ih `(!c. MEM c (Expr_consts e'') ==> _) ==> _`])]
    end)
QED

(* Lean: Fragment.WellDenoted_consts  Hygiene.lean:613 *)
Theorem WellDenoted_consts:
  !(L : 'V lib) M M' phi e. SetLib L ==>
    (!c. MEM c (Expr_consts e) ==> !ls. M c ls = M' c ls) ==>
    !rho. (WellDenoted L M phi rho e <=> WellDenoted L M' phi rho e)
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `e` >> Induct >>
  rw[Expr_consts_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM,
     WellDenoted_bvar, WellDenoted_sort, WellDenoted_const, WellDenoted_app,
     WellDenoted_lam, WellDenoted_pi, WellDenoted_letE]
  >| (let
    fun iv tm = mp_tac (Q.SPECL [`L`,`M`,`M'`,`phi`,tm] interp_consts) >> simp[] >> strip_tac
    fun wd tm = qpat_x_assum tm mp_tac >> simp[] >> strip_tac
    val head = iv `e` >> wd `(!c. MEM c (Expr_consts e) ==> _) ==> _`
    val second = wd `(!c. MEM c (Expr_consts e') ==> _) ==> _`
    in [head >> iv `e'` >> second >> simp[],
        head >> second >> simp[],
        head >> iv `e'` >> second >> simp[],
        iv `e'` >> second >> wd `(!c. MEM c (Expr_consts e'') ==> _) ==> _` >> simp[]]
    end)
QED

(* Lean: Fragment.interp_lparams  Hygiene.lean:642 *)
Theorem interp_lparams:
  !(L : 'V lib) M phi phi' ps e. SetLib L ==> Expr_lparamsIn ps e ==>
    (!n. MEM n ps ==> phi n = phi' n) ==>
    !rho. interp L M phi rho e = interp L M phi' rho e
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `e` >> Induct >>
  rw[Expr_lparamsIn_def, EVERY_MEM,
     interp_bvar, interp_sort, interp_const, interp_app, interp_lam, interp_pi, interp_letE]
  >| (let val level = irule Level_eval_congr >> qexists_tac `ps` >> simp[]
      in [AP_TERM_TAC >> level, AP_TERM_TAC >> rw[MAP_EQ_f] >> level] end)
QED
