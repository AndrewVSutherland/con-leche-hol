Theory CL3_Verify_Inductives_NestCallSyn_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Subst_1 CL_Kernel_ExprOps_1 CLT_Kernel_ExprOps CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Verify_Inductives_NestCallSyn_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.ErasedEq.substFvars  Verify_Inductives_NestCallSyn.lean:242 *)
Theorem CL_Expr_ErasedEq_substFvars:
  !(b:num) (D:num) (s:num -> CL_Expr) (x:CL_Expr) (y:CL_Expr).
    CL_Expr_ErasedEq x y ==> CL_Expr_ErasedEq (CL_Expr_substFvars b D s x) (CL_Expr_substFvars b D s y)
Proof
  rpt gen_tac >> qid_spec_tac ‘y’ >> qid_spec_tac ‘x’ >>
  Induct >> gen_tac >> Cases_on ‘y’ >>
  simp [CL_Expr_ErasedEq_def, CL_Expr_substFvars_def] >>
  rw [] >> fs [CL_Expr_ErasedEq_def, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Expr.substFvars_mkPisOf  Verify_Inductives_NestCallSyn.lean:279 *)
Theorem CL_Expr_substFvars_mkPisOf:
  !(b:num) (D:num) (s:num -> CL_Expr) (tele:CL_Expr list) (X:CL_Expr).
    CL_Expr_substFvars b D s (CL_Expr_mkPisOf tele X) =
      CL_Expr_mkPisOf (MAP (CL_Expr_substFvars b D s) tele) (CL_Expr_substFvars b D s X)
Proof
  rpt gen_tac >> qid_spec_tac ‘X’ >> qid_spec_tac ‘tele’ >>
  Induct >> simp [CL_Expr_mkPisOf_def, CL_Expr_substFvars_def]
QED

(* Lean: ConLeche.Expr.ErasedEq.mkPisOf_inv  Verify_Inductives_NestCallSyn.lean:288 *)
Theorem CL_Expr_ErasedEq_mkPisOf_inv:
  !(tele:CL_Expr list) (tele':CL_Expr list) (X:CL_Expr) (X':CL_Expr).
    LENGTH tele = LENGTH tele' ==>
    CL_Expr_ErasedEq (CL_Expr_mkPisOf tele X) (CL_Expr_mkPisOf tele' X') ==>
    (!(l:num) (p:CL_Expr) (p':CL_Expr).
       oEL l tele = SOME p ==> oEL l tele' = SOME p' ==> CL_Expr_ErasedEq p p') /\
    CL_Expr_ErasedEq X X'
Proof
  Induct >> Cases_on ‘tele'’ >>
  simp [CL_Expr_mkPisOf_def, CL_Expr_ErasedEq_def, oEL_def] >>
  rpt strip_tac >> res_tac >> gvs [] >>
  Cases_on ‘l’ >> fs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.substFvars_instantiateList  Verify_Inductives_NestCallSyn.lean:310 *)
Theorem CL_Expr_substFvars_instantiateList:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> CL_Expr_looseBVarsBounded 0 (s v)) ==>
    (!(m:num) (osW:CL_Expr list) (osR:CL_Expr list).
       LENGTH osW = m ==>
       LENGTH osR = m ==>
       (!(j:num).
          j < m ==>
          (?(ty:CL_Expr) (ty':CL_Expr).
             oEL j osW = SOME (CL_Expr_fvar (b + m - 1 - j) ty) /\
             oEL j osR = SOME (CL_Expr_fvar (D + m - 1 - j) ty'))) ==>
       (!(e:CL_Expr) (d:num).
          CL_Expr_ErasedEq (CL_Expr_instantiateList (CL_Expr_substFvars b D s e) osR d)
            (CL_Expr_substFvars b D s (CL_Expr_instantiateList e osW d))))
Proof
  rpt gen_tac >> strip_tac >> Induct
  >- (Cases_on ‘osW’ >> Cases_on ‘osR’ >>
      simp [CL_Expr_instantiateList_nil, CL_Expr_ErasedEq_rfl]) >>
  Cases_on ‘osW’ >> Cases_on ‘osR’ >> simp [] >>
  disch_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  rename1 ‘CL_Expr_instantiateList (CL_Expr_substFvars b D s e) (r::rs) d’ >>
  rename1 ‘CL_Expr_instantiateList e (w::ws) d’ >>
  ‘!j. j < m ==> ?ty ty'.
      oEL j ws = SOME (CL_Expr_fvar (b + m - 1 - j) ty) /\
      oEL j rs = SOME (CL_Expr_fvar (D + m - 1 - j) ty')’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!j. j < SUC m ==> _’ (mp_tac o Q.SPEC ‘SUC j’) >>
     ASM_REWRITE_TAC [oEL_def, LESS_MONO_EQ, numTheory.NOT_SUC, SUC_SUB1,
       DECIDE ``!a m j:num. a + SUC m - (SUC j + 1) = a + m - 1 - j``]) >>
  qpat_x_assum ‘!j. j < SUC m ==> _’
    (strip_assume_tac o SIMP_RULE (srw_ss ()) [oEL_def,
       DECIDE ``!a n:num. a + SUC n - 1 = a + n``] o Q.SPEC ‘0’) >>
  ‘CL_Expr_ErasedEq
     (CL_Expr_instantiateList (CL_Expr_substFvars b D s e) rs (d + 1))
     (CL_Expr_substFvars b D s (CL_Expr_instantiateList e ws (d + 1)))’ by
    (qpat_x_assum ‘!osW osR. _’ (mp_tac o Q.SPECL [‘ws’, ‘rs’]) >> simp []) >>
  fs [] >> simp [CL_Expr_instantiateList_cons] >>
  drule_then (fn th => simp [th]) CL_Expr_substFvars_instantiate1 >>
  irule CL_Expr_ErasedEq_instantiate1 >>
  ‘b <= b + m /\ b + m - b + D = D + m’ by decide_tac >>
  simp [CL_Expr_substFvars_fvar_ge, CL_Expr_ErasedEq_def]
QED
