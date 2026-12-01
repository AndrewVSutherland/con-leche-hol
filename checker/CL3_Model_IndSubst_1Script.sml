Theory CL3_Model_IndSubst_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL_Term_Subst_1 CL_Verify_Denote_Inst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AVExprSubst.liftN_liftN_absorb  Model_IndSubst.lean:35 *)
Theorem CL_Model_AVExprSubst_liftN_liftN_absorb:
  !(e:CL_Term_Term) (j:num) (k:num) (m:num).
    k <= j ==>
    j <= k + m ==>
    (!(n:num). CL_Term_Term_liftN n (CL_Term_Term_liftN m e k) j = CL_Term_Term_liftN (m + n) e k)
Proof
  Induct >> rw [CL_Term_Term_liftN_def, GSYM ADD1, ADD_CLAUSES] >>
  rpt (COND_CASES_TAC >> gvs [CL_Term_Term_liftN_def]) >> decide_tac
QED

(* Lean: ConLeche.Model.AVExprSubst.inst_liftN_absorb  Model_IndSubst.lean:77 *)
Theorem CL_Model_AVExprSubst_inst_liftN_absorb:
  !(e:CL_Term_Term) (j:num) (k:num) (m:num).
    j <= k ==>
    k <= j + m ==>
    (!(a:CL_Term_Term). CL_Term_Term_inst (CL_Term_Term_liftN (m + 1) e j) a k = CL_Term_Term_liftN m e j)
Proof
  Induct >> rw [CL_Term_Term_liftN_def, CL_Term_Term_inst_def, GSYM ADD1, ADD_CLAUSES] >>
  fs [GSYM ADD1, ADD_CLAUSES] >>
  rpt (COND_CASES_TAC >> gvs [CL_Term_Term_liftN_def, CL_Term_Term_inst_def]) >>
  decide_tac
QED

(* Lean: ConLeche.Model.AVExprSubst.inst_liftN_comm  Model_IndSubst.lean:121 *)
Theorem CL_Model_AVExprSubst_inst_liftN_comm:
  !(e:CL_Term_Term) (j:num) (k:num) (m:num).
    j + m <= k ==>
    (!(a:CL_Term_Term).
       CL_Term_Term_inst (CL_Term_Term_liftN m e j) a k =
         CL_Term_Term_liftN m (CL_Term_Term_inst e a (k - m)) j)
Proof
  Induct
  >- (rpt strip_tac >> rename1 `CL_Term_Term_bvar i` >>
      Cases_on `i < j`
      >- (`i < k /\ i < k - m` by decide_tac >>
          simp [CL_Term_Term_liftN_def, CL_Term_Term_inst_def]) >>
      Cases_on `i < k - m`
      >- (`i + m < k` by decide_tac >>
          simp [CL_Term_Term_liftN_def, CL_Term_Term_inst_def]) >>
      Cases_on `i = k - m`
      >- (`i + m = k` by decide_tac >>
          simp [CL_Term_Term_liftN_def, CL_Term_Term_inst_def] >>
          qspecl_then [`a`, `j`, `0`, `k - m`] mp_tac CL_Model_AVExprSubst_liftN_liftN_absorb >>
          simp []) >>
      `k < i + m /\ ~(i - 1 < j)` by decide_tac >>
      `~(i + m < k) /\ i + m <> k` by decide_tac >>
      simp [CL_Term_Term_liftN_def, CL_Term_Term_inst_def] >> decide_tac) >>
  rw [CL_Term_Term_liftN_def, CL_Term_Term_inst_def, GSYM ADD1, ADD_CLAUSES] >>
  `SUC k - m = SUC (k - m)` by decide_tac >>
  fs [GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.AVExprSubst.inst_inst_comm  Model_IndSubst.lean:179 *)
Theorem CL_Model_AVExprSubst_inst_inst_comm:
  !(e:CL_Term_Term) (j:num) (k:num).
    j <= k ==>
    (!(a:CL_Term_Term) (b:CL_Term_Term).
       CL_Term_Term_inst (CL_Term_Term_inst e b j) a k =
         CL_Term_Term_inst (CL_Term_Term_inst e a (k + 1)) (CL_Term_Term_inst b a (k - j)) j)
Proof
  Induct
  >- (rpt strip_tac >> rename1 `CL_Term_Term_bvar i` >>
      Cases_on `i < j`
      >- (`i < k /\ i < k + 1` by decide_tac >> simp [CL_Term_Term_inst_def]) >>
      Cases_on `i = j`
      >- (`i < k + 1` by decide_tac >> simp [CL_Term_Term_inst_def] >>
          qspecl_then [`b`, `0`, `k`, `j`] mp_tac CL_Model_AVExprSubst_inst_liftN_comm >>
          simp []) >>
      Cases_on `i < k + 1`
      >- (`i - 1 < k` by decide_tac >> simp [CL_Term_Term_inst_def]) >>
      Cases_on `i = k + 1`
      >- (`i - 1 = k` by decide_tac >> simp [CL_Term_Term_inst_def] >>
          qspecl_then [`a`, `0`, `j`, `k`] mp_tac CL_Model_AVExprSubst_inst_liftN_absorb >>
          simp []) >>
      `~(i - 1 < k) /\ i - 1 <> k /\ ~(i - 1 < j) /\ i - 1 <> j` by decide_tac >>
      simp [CL_Term_Term_inst_def]) >>
  rw [CL_Term_Term_inst_def, GSYM ADD1, SUB_MONO_EQ]
QED

(* Lean: ConLeche.Model.AVExprSubst.inst_eq_self_of_closed  Model_IndSubst.lean:237 *)
Theorem CL_Model_AVExprSubst_inst_eq_self_of_closed:
  !(X:CL_Term_Term).
    (!(k:num). CL_Term_Term_liftN 1 X k = X) ==> (!(a:CL_Term_Term) (k:num). CL_Term_Term_inst X a k = X)
Proof
  rpt strip_tac >>
  qspecl_then [`X`, `k`, `k`, `0`] mp_tac CL_Model_AVExprSubst_inst_liftN_absorb >>
  simp [CL_Term_Term_liftN_zero]
QED
