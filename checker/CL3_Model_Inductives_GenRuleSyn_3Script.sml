Theory CL3_Model_Inductives_GenRuleSyn_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Abstract_1 CL_Verify_Subst_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5
  CL3_Verify_Subst_6 CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_GenRuleSyn_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.openLamsM_length  Model_Inductives_GenRuleSyn.lean:102 *)
Theorem CL_Model_openLamsM_length:
  !(n:num) (e:CL_Expr) (j:num) (bs:CL_Expr list) (r:CL_Expr).
    CL_Model_openLamsM n e j = SOME (bs, r) ==> LENGTH bs = n
Proof
  Induct_on `n` >- simp [CL_Model_openLamsM_def] >>
  Cases_on `e` >> simp [CL_Model_openLamsM_def, OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> rename1 `CL_Model_openLamsM n _ _ = SOME z` >>
  PairCases_on `z` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.closeLams_bounded  Model_Inductives_GenRuleSyn.lean:124 *)
Theorem CL_Model_closeLams_bounded:
  !(nds:CL_Expr list) (hi:num) (cur:CL_Expr).
    (!(nd:CL_Expr). MEM nd nds ==> CL_Expr_looseBVarsBounded 0 nd) ==>
    CL_Expr_looseBVarsBounded 0 cur ==>
    CL_Expr_looseBVarsBounded 0 (CL_closeLams nds hi cur)
Proof
  Induct_on `nds` >>
  simp [CL_closeLams_def, CL_Expr_looseBVarsBounded_def,
        DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >>
  rename1 `CL_Expr_looseBVarsBounded _ (CL_Expr_abstract1 (CL_closeLams nds (hi + 1) cur) hi 0)` >>
  `CL_Expr_looseBVarsBounded 0 (CL_closeLams nds (hi + 1) cur)` by metis_tac [] >>
  mp_tac (Q.SPECL [`hi`, `CL_closeLams nds (hi + 1) cur`, `0`]
    CL_looseBVarsBounded_abstract1) >> simp []
QED

(* Lean: ConLeche.Model.open_of_erasedEq_closeLams  Model_Inductives_GenRuleSyn.lean:136 *)
Theorem CL_Model_open_of_erasedEq_closeLams:
  !(nds:CL_Expr list) (d:num) (body:CL_Expr) (e:CL_Expr).
    (!(p:CL_Expr). MEM p nds ==> CL_Expr_looseBVarsBounded 0 p) ==>
    CL_Expr_looseBVarsBounded 0 body ==>
    CL_Expr_ErasedEq e (CL_closeLams nds d body) ==>
    (?(bs:CL_Expr list) (rest:CL_Expr).
       CL_Model_openLamsM (LENGTH nds) e d = SOME (bs, rest) /\
       CL_Expr_ErasedEq rest body /\
       (!(i:num) (b:CL_Expr) (nd:CL_Expr).
          oEL i bs = SOME b ==> oEL i nds = SOME nd ==> CL_Expr_ErasedEq b nd))
Proof
  Induct_on `nds`
  >- (rw [CL_closeLams_def] >> qexistsl_tac [`[]`, `e`] >>
      simp [CL_Model_openLamsM_def, oEL_def]) >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_closeLams_def, CL_Expr_ErasedEq_def] >>
  rpt strip_tac >>
  `!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p` by metis_tac [] >>
  `CL_Expr_looseBVarsBounded 0 (CL_closeLams nds (d + 1) body)` by
    metis_tac [CL_Model_closeLams_bounded] >>
  `CL_Expr_ErasedEq (CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0)
     (CL_Expr_instantiate1 (CL_Expr_abstract1 (CL_closeLams nds (d + 1) body) d 0)
       (CL_Expr_fvar d h) 0)` by
    (irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_def]) >>
  `CL_Expr_ErasedEq (CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0)
     (CL_closeLams nds (d + 1) body)` by
    metis_tac [CL_Expr_ErasedEq_trans, CL_Model_erasedEq_abstract1_instantiate1] >>
  qpat_x_assum `!d body e. _` (qspecl_then
    [`d + 1`, `body`, `CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  strip_tac >>
  rename1 `CL_Model_openLamsM (LENGTH nds) _ _ = SOME (bs, rest)` >>
  qexistsl_tac [`C::bs`, `rest`] >>
  simp [CL_Model_openLamsM_def] >>
  Cases_on `i` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.find?_congr_mem  Model_Inductives_GenRuleSyn.lean:176 *)
Theorem CL_Model_findQ_congr_mem:
  !(p:'alpha -> bool) (q:'alpha -> bool) (l:'alpha list).
    (!(x:'alpha). MEM x l ==> (p x <=> q x)) ==> FIND p l = FIND q l
Proof
  gen_tac >> gen_tac >> Induct_on `l` >> simp [FIND_thm] >>
  metis_tac []
QED
