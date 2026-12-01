Theory CL3_Model_Inductives_GenClsFrame_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mem_take_of_fvar_lt  Model_Inductives_GenClsFrame.lean:742 *)
Theorem CL_Model_mem_take_of_fvar_lt:
  !(L:CL_Expr list) (b:num) (n:num).
    (!(k:num) (y:CL_Expr). oEL k L = SOME y ==> (?(ty:CL_Expr). y = CL_Expr_fvar (b + k) ty)) ==>
    (!(l:num # CL_Expr).
       MEM (CL_Expr_fvar (FST l) (SND l)) L ==>
       FST l < b + n ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) (TAKE n L))
Proof
  rw [MEM_EL] >>
  `oEL n' L = SOME (CL_Expr_fvar (FST l) (SND l))` by simp [oEL_THM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  `FST l = b + n'` by metis_tac [CL_Expr_11] >>
  `n' < n` by
    (qpat_x_assum `FST l = b + n'` mp_tac >>
     qpat_x_assum `FST l < b + n` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >> intLib.ARITH_TAC) >>
  qexists_tac `n'` >>
  Cases_on `n <= LENGTH L` >> simp [LENGTH_TAKE_EQ, EL_TAKE] >>
  metis_tac []
QED
