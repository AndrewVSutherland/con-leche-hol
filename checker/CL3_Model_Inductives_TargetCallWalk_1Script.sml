Theory CL3_Model_Inductives_TargetCallWalk_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Shift CL_Verify_Subst_1 CL_Kernel_Name_1 CLT_Prelude
  CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Model_Inductives_TargetCallTie_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substFvars_mkAppN  Model_Inductives_TargetCallWalk.lean:54 *)
Theorem CL_Model_substFvars_mkAppN:
  !(b:num) (D:num) (s:num -> CL_Expr) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_substFvars b D s (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_substFvars b D s f) (MAP (CL_Expr_substFvars b D s) ass)
Proof
  rpt gen_tac >> qid_spec_tac `f` >> qid_spec_tac `ass` >>
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_substFvars_def]
QED

(* Lean: ConLeche.Model.fvarsBelow_of_erasedEq  Model_Inductives_TargetCallWalk.lean:64 *)
Theorem CL_Model_fvarsBelow_of_erasedEq:
  !(d:num) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==> CL_Expr_fvarsBelow d b ==> CL_Expr_fvarsBelow d a
Proof
  gen_tac >> Induct >> simp [CL_Expr_fvarsBelow_def] >>
  rpt strip_tac >> qmatch_assum_rename_tac `CL_Expr_ErasedEq _ other` >>
  Cases_on `other` >> gvs [CL_Expr_ErasedEq_def, CL_Expr_fvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.nestOcc_replaceFVars_zero  Model_Inductives_TargetCallWalk.lean:103 *)
Theorem CL_Model_nestOcc_replaceFVars_zero:
  !(names:CL_Name list) (lo:num) (hi:num) (f:num -> CL_Expr option).
    (!(v:num) (y:CL_Expr). f v = SOME y ==> lo <= v /\ v < hi \/ ~CL_Expr_nestOcc names 0 0 y) ==>
    (!(e:CL_Expr). ~CL_Expr_nestOcc names lo hi e ==> ~CL_Expr_nestOcc names 0 0 (CL_Expr_replaceFVars f e))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_nestOcc_def, CL_Expr_replaceFVars_def, DE_MORGAN_THM] >>
  rpt gen_tac >>
  TRY (qmatch_goalsub_rename_tac `CL_Option_getD (ff idx) _` >>
    Cases_on `ff idx` >> simp [CL_Option_getD_def, CL_Expr_nestOcc_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.nestOcc_mkPisOf  Model_Inductives_TargetCallWalk.lean:146 *)
Theorem CL_Model_nestOcc_mkPisOf:
  !(names:CL_Name list) (lo:num) (hi:num) (tele:CL_Expr list) (X:CL_Expr).
    CL_Expr_nestOcc names lo hi (CL_Expr_mkPisOf tele X) <=>
      EXISTS (\(p:CL_Expr). CL_Expr_nestOcc names lo hi p) tele \/ CL_Expr_nestOcc names lo hi X
Proof
  rpt gen_tac >> qid_spec_tac `X` >> qid_spec_tac `tele` >>
  Induct >> simp [CL_Expr_mkPisOf_def, CL_Expr_nestOcc_def, DISJ_ASSOC]
QED

(* Lean: ConLeche.Model.nestOcc_mkAppN  Model_Inductives_TargetCallWalk.lean:154 *)
Theorem CL_Model_nestOcc_mkAppN:
  !(names:CL_Name list) (lo:num) (hi:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_nestOcc names lo hi (CL_Expr_mkAppN f ass) <=>
      CL_Expr_nestOcc names lo hi f \/ EXISTS (\(x:CL_Expr). CL_Expr_nestOcc names lo hi x) ass
Proof
  rpt gen_tac >> qid_spec_tac `f` >> qid_spec_tac `ass` >>
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_nestOcc_def, DISJ_ASSOC]
QED

(* Lean: ConLeche.Model.notPi_mkAppN  Model_Inductives_TargetCallWalk.lean:163 *)
Theorem CL_Model_notPi_mkAppN:
  !(f:CL_Expr). CL_Model_NotPi f ==> (!(ass:CL_Expr list). CL_Model_NotPi (CL_Expr_mkAppN f ass))
Proof
  qsuff_tac `!ass f. CL_Model_NotPi f ==> CL_Model_NotPi (CL_Expr_mkAppN f ass)`
  >- metis_tac [] >>
  Induct >> simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  first_x_assum irule >> simp [CL_Model_NotPi_def]
QED

(* Lean: ConLeche.Model.notPi_of_instantiateList  Model_Inductives_TargetCallWalk.lean:168 *)
Theorem CL_Model_notPi_of_instantiateList:
  !(os:CL_Expr list) (k:num) (e:CL_Expr).
    CL_Model_NotPi (CL_Expr_instantiateList e os k) ==> CL_Model_NotPi e
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Model_NotPi_def] >> disch_tac >>
  qx_genl_tac [`ty`, `body`] >> disch_tac >>
  qpat_x_assum `e = _` SUBST_ALL_TAC >>
  qpat_x_assum `!a b. _` (qspecl_then
    [`CL_Expr_instantiateList ty os k`, `CL_Expr_instantiateList body os (k + 1)`] mp_tac) >>
  simp [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Model.fvars_of_locList  Model_Inductives_TargetCallWalk.lean:176 *)
Theorem CL_Model_fvars_of_locList:
  !(rP:num) (fvsF:CL_Expr list).
    (!(l:num). l < LENGTH fvsF ==> (?(ty:CL_Expr). oEL l fvsF = SOME (CL_Expr_fvar (rP + l) ty))) ==>
    (!(x:CL_Expr). MEM x fvsF ==> (?(j:num) (ty:CL_Expr). x = CL_Expr_fvar j ty))
Proof
  simp [oEL_EQ_EL, MEM_EL] >> metis_tac []
QED

(* Lean: ConLeche.Model.fvarsBelow_mkPisOf  Model_Inductives_TargetCallWalk.lean:186 *)
Theorem CL_Model_fvarsBelow_mkPisOf:
  !(d:num) (tele:CL_Expr list) (X:CL_Expr).
    CL_Expr_fvarsBelow d (CL_Expr_mkPisOf tele X) ==>
    (!(p:CL_Expr). MEM p tele ==> CL_Expr_fvarsBelow d p) /\ CL_Expr_fvarsBelow d X
Proof
  rpt gen_tac >> qid_spec_tac `X` >> qid_spec_tac `tele` >>
  Induct >> simp [CL_Expr_mkPisOf_def, CL_Expr_fvarsBelow_def] >> metis_tac []
QED

Theorem fvarsBelow_mkAppN_all[local]:
  !d ass f. CL_Expr_fvarsBelow d (CL_Expr_mkAppN f ass) <=>
    CL_Expr_fvarsBelow d f /\ (!a. MEM a ass ==> CL_Expr_fvarsBelow d a)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_fvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.fvarsBelow_mkAppN_args  Model_Inductives_TargetCallWalk.lean:198 *)
Theorem CL_Model_fvarsBelow_mkAppN_args:
  !(d:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_fvarsBelow d (CL_Expr_mkAppN f ass) ==> (!(a:CL_Expr). MEM a ass ==> CL_Expr_fvarsBelow d a)
Proof
  metis_tac [fvarsBelow_mkAppN_all]
QED

(* Lean: ConLeche.Model.fvarsBelow_mkAppN_args.fvarsBelow_mkAppN_head  Model_Inductives_TargetCallWalk.lean:209 *)
Theorem CL_Model_fvarsBelow_mkAppN_args_fvarsBelow_mkAppN_head:
  !(d:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_fvarsBelow d (CL_Expr_mkAppN f ass) ==> CL_Expr_fvarsBelow d f
Proof
  metis_tac [fvarsBelow_mkAppN_all]
QED
