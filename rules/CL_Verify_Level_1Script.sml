Theory CL_Verify_Level_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.eval_subst_go  Verify_Level.lean:30 *)
Theorem CL_Level_eval_subst_go:
  !phi ks vs n. CL_Level_eval phi (CL_Level_subst_go ks vs n) = CL_Level_substFn phi ks vs n
Proof
  gen_tac >> Induct >> Cases_on `vs` >>
  simp [CL_Level_subst_go_def, CL_Level_substFn_def, CL_Level_eval_def] >> rw []
QED

(* Lean: ConLeche.Level.eval_subst  Verify_Level.lean:34 *)
Theorem CL_Level_eval_subst:
  !phi ks vs l. CL_Level_eval phi (CL_Level_subst ks vs l) = CL_Level_eval (CL_Level_substFn phi ks vs) l
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp [CL_Level_subst_def, CL_Level_eval_def, CL_Level_eval_subst_go]
QED

(* Lean: ConLeche.Level.eval_combining  Verify_Level.lean:38 *)
Theorem CL_Level_eval_combining:
  !phi l r. CL_Level_eval phi (CL_Level_combining l r) = MAX (CL_Level_eval phi l) (CL_Level_eval phi r)
Proof
  gen_tac >> Induct_on `l` >> Cases_on `r` >>
  simp [CL_Level_combining_def, CL_Level_eval_def, MAX_DEF]
QED

Theorem CL_Level_eval_simplify_imax_step[local]:
  !phi ls rs.
  CL_Level_eval phi
    (if ls = CL_Level_zero \/ ls = CL_Level_succ CL_Level_zero then rs
     else case rs of CL_Level_zero => CL_Level_zero
                   | CL_Level_succ _ => CL_Level_combining ls rs
                   | _ => CL_Level_imax ls rs) =
  CL_Level_eval phi (CL_Level_imax ls rs)
Proof
  rpt gen_tac >> Cases_on `ls = CL_Level_zero` >>
  Cases_on `ls = CL_Level_succ CL_Level_zero` >>
  Cases_on `rs` >> gvs [CL_Level_eval_def, CL_Level_eval_combining, MAX_DEF] >>
  rpt (IF_CASES_TAC >> gvs []) >> decide_tac
QED

(* Lean: ConLeche.Level.eval_simplify  Verify_Level.lean:42 *)
Theorem CL_Level_eval_simplify:
  !phi l. CL_Level_eval phi (CL_Level_simplify l) = CL_Level_eval phi l
Proof
  gen_tac >> Induct_on `l` >>
  simp [CL_Level_simplify_def, CL_Level_eval_combining,
        CL_Level_eval_simplify_imax_step, CL_Level_eval_def]
QED

(* Lean: ConLeche.Level.Sem  Verify_Level.lean:46 *)
Definition CL_Level_Sem_def:
  CL_Level_Sem l r (diff:int) <=> !phi. &(CL_Level_eval phi l) <= &(CL_Level_eval phi r) + diff
End

(* Lean: ConLeche.Level.bind_and_some_true  Verify_Level.lean:50 *)
Theorem CL_Level_bind_and_some_true:
  !x y. (case x of NONE => NONE | SOME ok => if ok then y else SOME F) = SOME T ==>
        x = SOME T /\ y = SOME T
Proof
  Cases >> simp [] >> gen_tac >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Level.bind_or_some_true  Verify_Level.lean:57 *)
Theorem CL_Level_bind_or_some_true:
  !x y. (case x of NONE => NONE | SOME ok => if ok then SOME T else y) = SOME T ==>
        x = SOME T \/ y = SOME T
Proof
  Cases >> simp [] >> gen_tac >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Level.upd  Verify_Level.lean:64 *)
Definition CL_Level_upd_def:
  CL_Level_upd (phi:CL_Name -> num) p v = (\n. if p = n then v else phi n)
End

(* Lean: ConLeche.Level.eval_subst_single  Verify_Level.lean:68 *)
Theorem CL_Level_eval_subst_single:
  !phi p v l. CL_Level_eval phi (CL_Level_subst [p] [v] l) =
              CL_Level_eval (CL_Level_upd phi p (CL_Level_eval phi v)) l
Proof
  simp [CL_Level_eval_subst] >> rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >>
  simp [FUN_EQ_THM, CL_Level_substFn_def, CL_Level_upd_def]
QED

Theorem CL_Level_option_guard[local]:
  !x (y:'a option) z.
    (case x of NONE => NONE | SOME T => y | SOME F => z) =
    (case x of NONE => NONE | SOME ok => if ok then y else z)
Proof
  Cases >> simp [] >> Cases >> simp []
QED

Theorem CL_Level_restore_upd[local]:
  !phi p k. CL_Level_upd (CL_Level_upd phi p k) p (phi p) = phi
Proof
  simp [FUN_EQ_THM, CL_Level_upd_def] >> metis_tac []
QED

(* Select equations for a single member of the mutual recursion. *)
fun level_equations c =
  List.filter (fn th =>
    same_const c (fst (strip_comb (lhs (snd (strip_forall (concl th)))))))
    (CONJUNCTS CL_Level_leqCore_def);

(* Lean: ConLeche.Level.byCases_sound  Verify_Level.lean:75 *)
Theorem CL_Level_byCases_sound:
  !fuel. (!l r diff. CL_Level_leqCore fuel l r diff = SOME T ==> CL_Level_Sem l r diff) ==>
    !p l r diff. CL_Level_byCases fuel p l r diff = SOME T ==> CL_Level_Sem l r diff
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  simp (LET_THM :: CL_Level_option_guard :: level_equations ``CL_Level_byCases``) >>
  disch_then (mp_tac o MATCH_MP CL_Level_bind_and_some_true) >>
  strip_tac >>
  qpat_x_assum `!l r diff. _` (fn th =>
    EVERY_ASSUM (fn eq => TRY (assume_tac (MATCH_MP th eq)))) >>
  fs [CL_Level_Sem_def, CL_Level_eval_simplify, CL_Level_eval_subst_single] >>
  gen_tac >> Cases_on `phi p` >-
    (qpat_x_assum `!phi. &(CL_Level_eval (CL_Level_upd phi p (CL_Level_eval phi CL_Level_zero)) l) <= _`
       (qspec_then `CL_Level_upd phi p 0` mp_tac) >>
     simp [CL_Level_eval_def] >>
     `CL_Level_upd (CL_Level_upd phi p 0) p 0 = phi` by
       metis_tac [CL_Level_restore_upd] >> simp []) >>
  qpat_x_assum `!phi. &(CL_Level_eval (CL_Level_upd phi p (CL_Level_eval phi (CL_Level_succ _))) l) <= _`
    (qspec_then `CL_Level_upd phi p n` mp_tac) >>
  `CL_Level_eval (CL_Level_upd phi p n) (CL_Level_succ (CL_Level_param p)) = SUC n`
    by simp [CL_Level_eval_def, CL_Level_upd_def, ADD1] >>
  simp [] >>
  `CL_Level_upd (CL_Level_upd phi p n) p (SUC n) = phi` by
    metis_tac [CL_Level_restore_upd] >> simp []
QED

(* Lean: ConLeche.Level.eval_imax_imax  Verify_Level.lean:100 *)
Theorem CL_Level_eval_imax_imax:
  !phi a x y. CL_Level_eval phi (CL_Level_imax a (CL_Level_imax x y)) =
              CL_Level_eval phi (CL_Level_max (CL_Level_imax a y) (CL_Level_imax x y))
Proof
  simp [CL_Level_eval_def, MAX_ASSOC, MAX_DEF] >> rpt gen_tac >>
  rpt (IF_CASES_TAC >> gvs []) >> decide_tac
QED

(* Lean: ConLeche.Level.eval_imax_max  Verify_Level.lean:104 *)
Theorem CL_Level_eval_imax_max:
  !phi a x y. CL_Level_eval phi (CL_Level_imax a (CL_Level_max x y)) =
              CL_Level_eval phi (CL_Level_max (CL_Level_imax a x) (CL_Level_imax a y))
Proof
  simp [CL_Level_eval_def, MAX_DEF] >> rpt gen_tac >>
  rpt (IF_CASES_TAC >> gvs []) >> decide_tac
QED

Theorem CL_Level_Sem_refl_diff[local]:
  !l diff. diff >= 0 ==> CL_Level_Sem l l diff
Proof
  rw [CL_Level_Sem_def] >> intLib.ARITH_TAC
QED

Theorem CL_Level_Sem_zero_diff[local]:
  !r diff. diff >= 0 ==> CL_Level_Sem CL_Level_zero r diff
Proof
  rw [CL_Level_Sem_def, CL_Level_eval_def] >> intLib.ARITH_TAC
QED

Theorem CL_Level_Sem_succ_l[local]:
  !l r diff. CL_Level_Sem l r (diff - 1) ==> CL_Level_Sem (CL_Level_succ l) r diff
Proof
  simp [CL_Level_Sem_def, CL_Level_eval_def, INT_ADD] >>
  rpt gen_tac >> disch_then (fn th => gen_tac >> qspec_then `phi` mp_tac th) >>
  intLib.ARITH_TAC
QED

Theorem CL_Level_Sem_succ_r[local]:
  !l r diff. CL_Level_Sem l r (diff + 1) ==> CL_Level_Sem l (CL_Level_succ r) diff
Proof
  simp [CL_Level_Sem_def, CL_Level_eval_def, INT_ADD] >>
  rpt gen_tac >> disch_then (fn th => gen_tac >> qspec_then `phi` mp_tac th) >>
  intLib.ARITH_TAC
QED

Theorem CL_Level_Sem_max_l[local]:
  !a b r diff. CL_Level_Sem a r diff /\ CL_Level_Sem b r diff ==>
               CL_Level_Sem (CL_Level_max a b) r diff
Proof
  simp [CL_Level_Sem_def, CL_Level_eval_def, MAX_DEF] >>
  rpt gen_tac >> strip_tac >> gen_tac >> IF_CASES_TAC >> simp []
QED

Theorem CL_Level_Sem_max_r[local]:
  !l a b diff. CL_Level_Sem l a diff \/ CL_Level_Sem l b diff ==>
               CL_Level_Sem l (CL_Level_max a b) diff
Proof
  simp [CL_Level_Sem_def, CL_Level_eval_def, MAX_DEF] >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  first_x_assum (qspec_then `phi` mp_tac) >>
  IF_CASES_TAC >> simp [] >> intLib.ARITH_TAC
QED

Theorem CL_Level_imaxRules_sound_aux[local]:
  !fuel. (!l r diff. CL_Level_leqCore fuel l r diff = SOME T ==> CL_Level_Sem l r diff) ==>
  !l r diff. CL_Level_imaxRules fuel l r diff = SOME T ==> CL_Level_Sem l r diff
Proof
  gen_tac >> strip_tac >>
  `!p l r diff. CL_Level_byCases fuel p l r diff = SOME T ==> CL_Level_Sem l r diff`
    by metis_tac [CL_Level_byCases_sound] >>
  Cases_on `l` >> Cases_on `r` >> gen_tac >>
  REPEAT (fn (asl,w) =>
    let
      val [_,l,r,_] = snd (strip_comb (lhs (fst (dest_imp w))))
      fun splittable t =
        same_const (fst (strip_comb t)) ``CL_Level_imax`` andalso is_var (rand t)
    in
      case List.find splittable [l,r] of
        NONE => NO_TAC (asl,w)
      | SOME t => STRUCT_CASES_TAC (SPEC (rand t) CL_Level_nchotomy) (asl,w)
    end) >>
  simp (level_equations ``CL_Level_imaxRules``) >> strip_tac >>
  FIRST [qpat_x_assum `!p l r diff. _` (fn th => drule_then ACCEPT_TAC th),
         qpat_x_assum `!l r diff. _` (fn th => drule_then mp_tac th) >>
         simp [CL_Level_Sem_def, CL_Level_eval_simplify, CL_Level_eval_imax_imax, CL_Level_eval_imax_max]]
QED

Theorem CL_Level_rest_sound_aux[local]:
  !fuel. (!l r diff. CL_Level_leqCore fuel l r diff = SOME T ==> CL_Level_Sem l r diff) ==>
  !l r diff. CL_Level_rest fuel l r diff = SOME T ==> CL_Level_Sem l r diff
Proof
  gen_tac >> strip_tac >>
  `!l r diff. CL_Level_imaxRules fuel l r diff = SOME T ==> CL_Level_Sem l r diff`
    by metis_tac [CL_Level_imaxRules_sound_aux] >>
  Cases_on `l` >> Cases_on `r` >>
  simp (CL_Level_option_guard :: level_equations ``CL_Level_rest``) >>
  rpt gen_tac >> TRY (IF_CASES_TAC >> gvs []) >> TRY strip_tac >> gvs [] >>
  TRY (qpat_x_assum `(case _ of NONE => NONE | SOME ok => if ok then _ else SOME F) = SOME T`
    (strip_assume_tac o MATCH_MP CL_Level_bind_and_some_true)) >>
  TRY (qpat_x_assum `(case _ of NONE => NONE | SOME ok => if ok then SOME T else _) = SOME T`
    (strip_assume_tac o MATCH_MP CL_Level_bind_or_some_true)) >>
  metis_tac [CL_Level_Sem_refl_diff, CL_Level_Sem_zero_diff,
             CL_Level_Sem_succ_l, CL_Level_Sem_succ_r, CL_Level_Sem_max_l, CL_Level_Sem_max_r]
QED

(* Lean: ConLeche.Level.leqCore_sound  Verify_Level.lean:108 *)
Theorem CL_Level_leqCore_sound:
  !fuel l r diff. CL_Level_leqCore fuel l r diff = SOME T ==> CL_Level_Sem l r diff
Proof
  Induct_on `fuel` >> simp (level_equations ``CL_Level_leqCore``) >>
  strip_tac >> rpt gen_tac >>
  IF_CASES_TAC >- (gvs [] >> metis_tac [CL_Level_Sem_zero_diff]) >>
  IF_CASES_TAC >> simp [] >>
  metis_tac [CL_Level_rest_sound_aux]
QED

(* Lean: ConLeche.Level.leq_sound  Verify_Level.lean:165 *)
Theorem CL_Level_leq_sound:
  !l r. CL_Level_leq l r = SOME T ==> !phi. CL_Level_eval phi l <= CL_Level_eval phi r
Proof
  rw [CL_Level_leq_def] >>
  drule_then mp_tac CL_Level_leqCore_sound >>
  simp [CL_Level_Sem_def, CL_Level_eval_simplify, INT_LE]
QED

(* Lean: ConLeche.Level.isEquiv_eq_withoutPtr  Verify_Level.lean:172 *)
Theorem CL_Level_isEquiv_eq_withoutPtr:
  !l r. CL_Level_isEquiv l r =
    (if CL_Level_simplify l = CL_Level_simplify r then SOME T
     else case CL_Level_leq l r of NONE => NONE | SOME ok => if ok then CL_Level_leq r l else SOME F)
Proof
  rw [CL_Level_isEquiv_def] >> Cases_on `l = r` >> gvs []
QED

(* Lean: ConLeche.Level.isEquiv_sound  Verify_Level.lean:193 *)
Theorem CL_Level_isEquiv_sound:
  !l r. CL_Level_isEquiv l r = SOME T ==> !phi. CL_Level_eval phi l = CL_Level_eval phi r
Proof
  simp [CL_Level_isEquiv_eq_withoutPtr] >> rpt gen_tac >>
  Cases_on `CL_Level_simplify l = CL_Level_simplify r` >> simp [] >-
    (gen_tac >> qpat_x_assum `CL_Level_simplify l = CL_Level_simplify r`
      (mp_tac o AP_TERM ``CL_Level_eval phi``) >> simp [CL_Level_eval_simplify]) >>
  disch_then (strip_assume_tac o MATCH_MP CL_Level_bind_and_some_true) >>
  gen_tac >>
  qpat_x_assum `CL_Level_leq l r = SOME T`
    (qspec_then `phi` assume_tac o MATCH_MP CL_Level_leq_sound) >>
  qpat_x_assum `CL_Level_leq r l = SOME T`
    (qspec_then `phi` assume_tac o MATCH_MP CL_Level_leq_sound) >>
  metis_tac [LESS_EQUAL_ANTISYM]
QED
