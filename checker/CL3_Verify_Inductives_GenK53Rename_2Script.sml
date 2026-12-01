Theory CL3_Verify_Inductives_GenK53Rename_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Subst_1 CLT_Kernel_ExprOps CL3_Verify_Inductives_ClassMatchRun_1
  CL3_Verify_Inductives_ClassMatchRun_2 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Verify_Inductives_GenK53Rename_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.gk_erasedEqs_get  Verify_Inductives_GenK53Rename.lean:263 *)
Theorem CL_gk_erasedEqs_get:
  !(ass:CL_Expr list) (bs:CL_Expr list).
    CL_ErasedEqs ass bs ==>
    (!(l:num) (x:CL_Expr). oEL l ass = SOME x ==> (?(y:CL_Expr). oEL l bs = SOME y /\ CL_Expr_ErasedEq x y))
Proof
  Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_ErasedEqs_def, oEL_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `l` >>
  gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.gk_teleMap_eq  Verify_Inductives_GenK53Rename.lean:276 *)
Theorem CL_gk_teleMap_eq:
  !(tA:CL_Expr list) (tB:CL_Expr list).
    LENGTH tA = LENGTH tB ==>
    (!(l:num) (q:CL_Expr) (q':CL_Expr). oEL l tA = SOME q ==> oEL l tB = SOME q' ==> CL_Expr_ErasedEq q q') ==>
    MAP CL_Expr_eraseFVarTys tA = MAP CL_Expr_eraseFVarTys tB
Proof
  rw [LIST_EQ_REWRITE] >>
  gvs [EL_MAP, oEL_EQ_EL, CL_Expr_eraseFVarTys_eq_iff] >>
  metis_tac []
QED

(* Lean: ConLeche.gk_substFvars_mkAppN  Verify_Inductives_GenK53Rename.lean:289 *)
Theorem CL_gk_substFvars_mkAppN:
  !(b:num) (D:num) (s:num -> CL_Expr) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_substFvars b D s (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_substFvars b D s f) (MAP (CL_Expr_substFvars b D s) ass)
Proof
  ntac 3 gen_tac >> Induct_on `ass` >>
  simp [CL_Expr_mkAppN_def, CL_Expr_substFvars_def]
QED

(* Lean: ConLeche.gk_erase_substFvars_erase  Verify_Inductives_GenK53Rename.lean:297 *)
Theorem CL_gk_erase_substFvars_erase:
  !(b:num) (D:num) (s:num -> CL_Expr) (x:CL_Expr).
    CL_Expr_eraseFVarTys (CL_Expr_substFvars b D s (CL_Expr_eraseFVarTys x)) =
      CL_Expr_eraseFVarTys (CL_Expr_substFvars b D s x)
Proof
  rpt gen_tac >> simp [CL_Expr_eraseFVarTys_eq_iff] >>
  irule CL_Expr_ErasedEq_substFvars >>
  simp [GSYM CL_Expr_eraseFVarTys_eq_iff, CL_gk_erase_erase]
QED

(* Lean: ConLeche.gk_argsSubst_erase  Verify_Inductives_GenK53Rename.lean:302 *)
Theorem CL_gk_argsSubst_erase:
  !(b:num) (D:num) (s:num -> CL_Expr) (t:CL_Expr list).
    MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars b D s) t) =
      MAP (\(x:CL_Expr). CL_Expr_eraseFVarTys (CL_Expr_substFvars b D s x)) (MAP CL_Expr_eraseFVarTys t)
Proof
  ntac 3 gen_tac >> Induct_on `t` >>
  simp [CL_gk_erase_substFvars_erase]
QED
