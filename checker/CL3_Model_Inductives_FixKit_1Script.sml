Theory CL3_Model_Inductives_FixKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Expr CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.idxUniv  Model_Inductives_FixKit.lean:53 *)
Definition CL_Model_idxUniv_def:
  (CL_Model_idxUniv : (CL_Name -> num) -> CL_Level list -> num) (psi:CL_Name -> num) (isorts:CL_Level list) =
    FOLDL (\x x1. MAX x x1) 0 (MAP (CL_Level_eval psi) isorts)
End

Theorem foldl_max_acc_bound[local]:
  !(l:num list) a. a <= FOLDL (\x y. MAX x y) a l
Proof
  Induct_on `l` >> simp [] >> rpt gen_tac >>
  irule LESS_EQ_TRANS >> qexists_tac `MAX a h` >>
  conj_tac >- simp [MAX_LE] >>
  first_x_assum (qspec_then `MAX a h` ACCEPT_TAC)
QED

(* Lean: ConLeche.Model.le_foldl_max  Model_Inductives_FixKit.lean:58 *)
Theorem CL_Model_le_foldl_max:
  !(l:num list) (a:num) (x:num). MEM x l ==> x <= FOLDL (\x1 x2. MAX x1 x2) a l
Proof
  Induct_on `l` >> simp [] >> rpt gen_tac >> strip_tac >-
    (irule LESS_EQ_TRANS >> qexists_tac `MAX a h` >>
     conj_tac >- simp [MAX_LE] >>
     ACCEPT_TAC (Q.SPECL [`l`, `MAX a h`] foldl_max_acc_bound)) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.le_foldl_max.foldl_max_ge  Model_Inductives_FixKit.lean:66 *)
Theorem CL_Model_le_foldl_max_foldl_max_ge:
  !(l:num list) (a:num). a <= FOLDL (\x x1. MAX x x1) a l
Proof
  ACCEPT_TAC foldl_max_acc_bound
QED

(* Lean: ConLeche.Model.eval_le_idxUniv  Model_Inductives_FixKit.lean:73 *)
Theorem CL_Model_eval_le_idxUniv:
  !(psi:CL_Name -> num) (isorts:CL_Level list) (j:num) (s:CL_Level).
    oEL j isorts = SOME s ==> CL_Level_eval psi s <= CL_Model_idxUniv psi isorts
Proof
  rw [CL_Model_idxUniv_def] >> irule CL_Model_le_foldl_max >>
  simp [MEM_MAP] >> qexists_tac `s` >> fs [oEL_EQ_EL, MEM_EL] >>
  metis_tac []
QED
