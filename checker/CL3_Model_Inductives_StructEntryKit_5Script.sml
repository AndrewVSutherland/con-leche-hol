Theory CL3_Model_Inductives_StructEntryKit_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name CL_Kernel_CoreDefs_1
  CLT_Kernel_ExprOps CL_Verify_Subst_1 CL_Verify_Denote_IndFrame_1 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem open_leaf_below_start[local]:
  !n e d fvs oo i.
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    i < d ==>
    (!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l <> i) ==>
    !l. (MEM l (CL_Expr_fvarLeaves oo) \/
         (?x. MEM x fvs /\ MEM l (CL_Expr_fvarLeaves x))) ==> FST l <> i
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >>
  drule CL_Verify_openPisAtFvars_leaves >> disch_then drule >> strip_tac
  >- metis_tac [] >>
  `?k. oEL k fvs = SOME (CL_Expr_fvar (FST l) (SND l))`
    by metis_tac [oEL_EQ_EL, MEM_EL] >>
  drule CL_openPisAtFvars_index >> disch_then drule >>
  simp [] >> decide_tac
QED

Theorem open_leaf_free_step[local]:
  CL_openPisAtFvars (SUC n) e d = SOME (fvs, oo) ==>
  ?dom body tail. e = CL_Expr_forallE dom body /\
    fvs = CL_Expr_fvar d dom :: tail /\
    CL_openPisAtFvars n (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)
      (d + 1) = SOME (tail, oo)
Proof
  Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

Theorem strip_leaf_free_step[local]:
  CL_Expr_stripPis (SUC k) (CL_Expr_forallE dom body) = SOME (bs, rest) ==>
  ?ds. CL_Expr_stripPis k body = SOME (ds, rest)
Proof
  Cases_on `CL_Expr_stripPis k body` >> simp [CL_Expr_stripPis_def] >>
  PairCases_on `x` >> simp []
QED

Theorem strip_leaf_free_inst[local]:
  !d dom.
  CL_Expr_stripPis (SUC m) body = SOME (ds, rest) ==>
  ~CL_Expr_hasLooseBVar 0 rest ==>
  ?ds' rest'.
    CL_Expr_stripPis (SUC m) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) = SOME (ds', rest') /\
    ~CL_Expr_hasLooseBVar 0 rest'
Proof
  rpt strip_tac >>
  `IS_SOME (CL_Expr_stripPis (SUC m) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0))`
    by metis_tac [CL_Expr_stripPis_instantiate1_isSome, IS_SOME_DEF] >>
  Cases_on `CL_Expr_stripPis (SUC m) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)` >> gvs [] >>
  PairCases_on `x` >> simp [] >>
  `x1 = CL_Expr_instantiate1 rest (CL_Expr_fvar d dom) (SUC m)`
    by metis_tac [CL_Expr_stripPis_instantiate1_eq, ADD_CLAUSES] >>
  simp [CL_Model_hasLooseBVar_instantiate1_lt, CL_Model_fvar_hasLooseBVar]
QED

Theorem instantiate_leaf_avoids[local]:
  !dom body d i.
  (!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_forallE dom body)) ==> FST l <> i) ==>
  d <> i ==>
  !l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)) ==> FST l <> i
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> disch_tac >>
  drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >> strip_tac >>
  gvs [CL_Expr_fvarLeaves_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.openPisAtFvars_leaf_free  Model_Inductives_StructEntryKit.lean:554 *)
Theorem CL_Model_openPisAtFvars_leaf_free:
  !(n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr) (m:num) (bs:CL_Expr list) (rest:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    m < n ==>
    CL_Expr_stripPis (m + 1) e = SOME (bs, rest) ==>
    ~CL_Expr_hasLooseBVar 0 rest ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l <> d + m) ==>
    (!(k:num).
       m < k ==>
       (!(x:CL_Expr).
          oEL k fvs = SOME x ==> (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> FST l <> d + m))) /\
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves oo) ==> FST l <> d + m)
Proof
  Induct_on `n` >> simp [] >>
  rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP open_leaf_free_step) >>
  gvs [] >>
  rename1 `CL_openPisAtFvars n (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) (d + 1) = SOME (tail, oo)` >>
  simp [GSYM ADD1] >> rpt disch_tac >>
  drule_then strip_assume_tac strip_leaf_free_step >>
  Cases_on `m`
  >- (gvs [CL_Expr_stripPis_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
      `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)) ==> FST l <> d`
        by metis_tac [CL_Model_fvarLeaves_instantiate1_of_not_hasLooseBVar] >>
      drule open_leaf_below_start >>
      disch_then (qspec_then `d` mp_tac) >> simp [] >> strip_tac >>
      gen_tac >> Cases_on `k` >> simp [oEL_def] >> metis_tac [MEM_EL, oEL_EQ_EL]) >>
  rename1 `CL_Expr_stripPis (SUC m) body = SOME (ds, rest)` >>
  qpat_x_assum `CL_Expr_stripPis (SUC m) body = SOME (ds, rest)` (fn hst =>
    qpat_x_assum `~CL_Expr_hasLooseBVar 0 rest` (fn hfree =>
      strip_assume_tac
        (MP (MATCH_MP (Q.SPECL [`d`, `dom`] strip_leaf_free_inst) hst) hfree))) >>
  rename1 `CL_Expr_stripPis (SUC m) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) = SOME (ds', rest')` >>
  `d + SUC m = (d + 1) + m` by decide_tac >>
  `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)) ==> FST l <> (d + 1) + m`
    by (`d <> (d + 1) + m` by decide_tac >>
        qpat_x_assum `d + SUC m = (d + 1) + m` (fn hi =>
          qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_forallE dom body)) ==> _` (fn hf =>
            qpat_x_assum `d <> (d + 1) + m` (fn hd =>
              ACCEPT_TAC (MP (MP (Q.SPECL [`dom`, `body`, `d`, `(d + 1) + m`] instantiate_leaf_avoids)
                (SUBS [hi] hf)) hd))))) >>
  qpat_x_assum `!e d fvs oo m bs rest. _` (qspecl_then
    [`CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`, `d + 1`, `tail`, `oo`, `m`, `ds'`, `rest'`] mp_tac) >>
  gvs [ADD1] >> strip_tac >>
  gen_tac >> Cases_on `k` >> fs [oEL_def, GSYM ADD1] >> metis_tac []
QED
