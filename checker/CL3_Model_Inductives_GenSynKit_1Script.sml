Theory CL3_Model_Inductives_GenSynKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_CoreDefs CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_InstLevels_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stripPis_isSome_of_piCount  Model_Inductives_GenSynKit.lean:34 *)
Theorem CL_Model_stripPis_isSome_of_piCount:
  !(n:num) (e:CL_Expr). n <= CL_Model_piCount e ==> IS_SOME (CL_Expr_stripPis n e)
Proof
  Induct >> Cases_on `e` >>
  simp [CL_Expr_stripPis_def, CL_Model_piCount_def, GSYM ADD1, IS_SOME_MAP]
QED

(* Lean: ConLeche.Model.PiConcl  Model_Inductives_GenSynKit.lean:48 *)
Definition CL_Model_PiConcl_def:
  ((CL_Model_PiConcl : CL_Name -> CL_Level list -> num -> num -> CL_Expr -> bool) (II:CL_Name)
     (us:CL_Level list)
     (m:num)
     0
     (e:CL_Expr) <=>
     (?(args:CL_Expr list). e = CL_Expr_mkAppN (CL_Expr_const II us) args /\ LENGTH args = m)) /\
  ((CL_Model_PiConcl : CL_Name -> CL_Level list -> num -> num -> CL_Expr -> bool) (II:CL_Name)
     (us:CL_Level list)
     (m:num)
     (SUC (n:num))
     (CL_Expr_forallE _ b) <=>
     CL_Model_PiConcl II us m n b) /\
  ((CL_Model_PiConcl : CL_Name -> CL_Level list -> num -> num -> CL_Expr -> bool) (II:CL_Name)
     (us:CL_Level list)
     (m:num)
     (SUC _)
     _ <=>
     F)
End

(* Lean: ConLeche.Model.piConcl_of_stripPis  Model_Inductives_GenSynKit.lean:55 *)
Theorem CL_Model_piConcl_of_stripPis:
  !(II:CL_Name) (us:CL_Level list) (m:num) (n:num) (e:CL_Expr) (bs:CL_Expr list) (args:CL_Expr list).
    CL_Expr_stripPis n e = SOME (bs, CL_Expr_mkAppN (CL_Expr_const II us) args) ==>
    LENGTH args = m ==>
    CL_Model_PiConcl II us m n e
Proof
  rpt gen_tac >> qid_spec_tac `args` >> qid_spec_tac `bs` >>
  qid_spec_tac `e` >> qid_spec_tac `n` >> Induct
  >- (rw [CL_Expr_stripPis_def, CL_Model_PiConcl_def] >> metis_tac []) >>
  Cases_on `e` >> simp [CL_Expr_stripPis_def, CL_Model_PiConcl_def] >>
  rpt gen_tac >> rename1 `CL_Expr_stripPis n b` >>
  Cases_on `CL_Expr_stripPis n b` >> fs [] >>
  PairCases_on `x` >> gvs [] >> metis_tac []
QED

Theorem GenSynKit_mkAppN_map:
  !(f:CL_Expr -> CL_Expr).
    (!x y. f (CL_Expr_app x y) = CL_Expr_app (f x) (f y)) ==>
    !args h. f (CL_Expr_mkAppN h args) = CL_Expr_mkAppN (f h) (MAP f args)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [CL_Expr_mkAppN_def]
QED

Theorem GenSynKit_mkAppN_instantiate1:
  !v args h k.
    CL_Expr_instantiate1 (CL_Expr_mkAppN h args) v k =
    CL_Expr_mkAppN (CL_Expr_instantiate1 h v k)
      (MAP (\x. CL_Expr_instantiate1 x v k) args)
Proof
  rpt gen_tac >>
  mp_tac (Q.SPEC `(\x. CL_Expr_instantiate1 x v k)` GenSynKit_mkAppN_map) >>
  simp [CL_Expr_instantiate1_def]
QED

Theorem GenSynKit_instantiateLevelParams_mkAppN:
  !ks vs args h.
    CL_Expr_instantiateLevelParams ks vs (CL_Expr_mkAppN h args) =
    CL_Expr_mkAppN (CL_Expr_instantiateLevelParams ks vs h)
      (MAP (\x. CL_Expr_instantiateLevelParams ks vs x) args)
Proof
  rpt gen_tac >>
  mp_tac (Q.SPEC `(\x. CL_Expr_instantiateLevelParams ks vs x)` GenSynKit_mkAppN_map) >>
  simp [CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.Model.piConcl_instantiate1  Model_Inductives_GenSynKit.lean:73 *)
Theorem CL_Model_piConcl_instantiate1:
  !(II:CL_Name) (us:CL_Level list) (m:num) (v:CL_Expr) (n:num) (e:CL_Expr) (k:num).
    CL_Model_PiConcl II us m n e ==> CL_Model_PiConcl II us m n (CL_Expr_instantiate1 e v k)
Proof
  rpt gen_tac >> qid_spec_tac `k` >> qid_spec_tac `e` >>
  qid_spec_tac `n` >> Induct
  >- (rw [CL_Model_PiConcl_def] >>
      qexists_tac `MAP (\x. CL_Expr_instantiate1 x v k) args` >>
      simp [GenSynKit_mkAppN_instantiate1, CL_Expr_instantiate1_def]) >>
  Cases_on `e` >>
  simp [CL_Model_PiConcl_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.piConcl_instantiateLevelParams  Model_Inductives_GenSynKit.lean:84 *)
Theorem CL_Model_piConcl_instantiateLevelParams:
  !(II:CL_Name) (us:CL_Level list) (m:num) (ks:CL_Name list) (vs:CL_Level list) (n:num) (e:CL_Expr).
    CL_Model_PiConcl II us m n e ==>
    CL_Model_PiConcl II (MAP (CL_Level_subst ks vs) us) m n (CL_Expr_instantiateLevelParams ks vs e)
Proof
  rpt gen_tac >> qid_spec_tac `e` >> qid_spec_tac `n` >> Induct
  >- (rw [CL_Model_PiConcl_def] >>
      qexists_tac `MAP (\x. CL_Expr_instantiateLevelParams ks vs x) args` >>
      simp [GenSynKit_instantiateLevelParams_mkAppN, CL_Expr_instantiateLevelParams_def]) >>
  Cases_on `e` >>
  simp [CL_Model_PiConcl_def, CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.Model.piConcl_instPisWith  Model_Inductives_GenSynKit.lean:97 *)
Theorem CL_Model_piConcl_instPisWith:
  !(II:CL_Name) (us:CL_Level list) (m:num) (n:num) (ds:CL_Expr list) (e:CL_Expr) (e':CL_Expr).
    CL_Model_PiConcl II us m (LENGTH ds + n) e ==>
    CL_instPisWith ds e = SOME e' ==>
    CL_Model_PiConcl II us m n e'
Proof
  rpt gen_tac >> qid_spec_tac `e'` >> qid_spec_tac `e` >>
  qid_spec_tac `ds` >> Induct
  >- (simp [CL_instPisWith_def] >> metis_tac []) >>
  Cases_on `e` >>
  simp [CL_Model_PiConcl_def, CL_instPisWith_def, ADD_CLAUSES] >>
  rpt gen_tac >>
  rename1 `CL_instPisWith ds (CL_Expr_instantiate1 b a 0) = SOME result` >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`CL_Expr_instantiate1 b a 0`, `result`] mp_tac) >>
  simp [] >> disch_then irule >>
  irule CL_Model_piConcl_instantiate1 >> simp []
QED

(* Lean: ConLeche.Model.piConcl_open  Model_Inductives_GenSynKit.lean:114 *)
Theorem CL_Model_piConcl_open:
  !(II:CL_Name) (us:CL_Level list) (m:num) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (cb:CL_Expr).
    CL_Model_PiConcl II us m n e ==>
    CL_openPisAtFvars n e d = SOME (fvs, cb) ==>
    CL_Model_PiConcl II us m 0 cb
Proof
  rpt gen_tac >> qid_spec_tac `cb` >> qid_spec_tac `fvs` >>
  qid_spec_tac `d` >> qid_spec_tac `e` >> qid_spec_tac `n` >> Induct
  >- (simp [CL_openPisAtFvars_def] >> metis_tac []) >>
  Cases_on `e` >> simp [CL_openPisAtFvars_def] >>
  rpt gen_tac >> strip_tac >> BasicProvers.PURE_TOP_CASE_TAC >> gvs [] >>
  PairCases_on `x` >> gvs [] >> strip_tac >> gvs [] >>
  qpat_assum `CL_openPisAtFvars _ _ _ = SOME _` (fn th =>
    first_x_assum (fn ih =>
      let val (_,d) = dest_comb (lhs (concl th))
          val (_,e) = dest_comb (rator (lhs (concl th)))
          val (fvs,cb) = pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl th)))
      in match_mp_tac (SIMP_RULE (srw_ss ()) [th] (SPECL [e,d,fvs,cb] ih)) end)) >>
  irule CL_Model_piConcl_instantiate1 >> fs [CL_Model_PiConcl_def]
QED
