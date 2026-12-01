Theory CL3_Verify_Shift_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Verify_Shift CL_Verify_Shift_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_2 CL_Kernel_Expr_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem shiftFrom_left_inverse_local[local]:
  !p e. CL_Expr_unshiftFrom p (CL_Expr_shiftFrom p e) = e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_unshiftFrom_def] >>
  rw [CL_Expr_unshiftFrom_def] >>
  fs [GSYM ADD1, GSYM LESS_EQ_IFF_LESS_SUC, NOT_LESS]
QED

(* Lean: ConLeche.Expr.shiftFrom_injective  Verify_Shift.lean:499 *)
Theorem CL_Expr_shiftFrom_injective:
  !(p:num) (a:CL_Expr) (b:CL_Expr). CL_Expr_shiftFrom p a = CL_Expr_shiftFrom p b ==> a = b
Proof
  metis_tac [shiftFrom_left_inverse_local]
QED

(* Lean: ConLeche.Expr.shiftLeaf  Verify_Shift.lean:505 *)
Definition CL_Expr_shiftLeaf_def:
  (CL_Expr_shiftLeaf : num -> num # CL_Expr -> num # CL_Expr) (p:num) (l:num # CL_Expr) =
    if p <= FST l then (FST l + 1, CL_Expr_shiftFrom p (SND l)) else l
End

(* Lean: ConLeche.Expr.shiftLeaf_injective  Verify_Shift.lean:509 *)
Theorem CL_Expr_shiftLeaf_injective:
  !(p:num) (l1:num # CL_Expr) (l2:num # CL_Expr).
    CL_Expr_shiftLeaf p l1 = CL_Expr_shiftLeaf p l2 ==> l1 = l2
Proof
  rpt gen_tac >> PairCases_on `l1` >> PairCases_on `l2` >>
  rw [CL_Expr_shiftLeaf_def] >> fs [] >>
  TRY (intLib.ARITH_TAC) >> metis_tac [CL_Expr_shiftFrom_injective]
QED

(* Lean: ConLeche.Expr.map_shiftLeaf_eq_self  Verify_Shift.lean:570 *)
Theorem CL_Expr_map_shiftLeaf_eq_self:
  !(p:num) (ls:(num # CL_Expr) list).
    (!(l:num # CL_Expr). MEM l ls ==> FST l < p) ==> MAP (CL_Expr_shiftLeaf p) ls = ls
Proof
  gen_tac >> Induct_on `ls` >>
  simp [DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  simp [CL_Expr_shiftLeaf_def, NOT_LESS_EQUAL]
QED

(* Lean: ConLeche.Expr.fvarLeaves_shiftFrom  Verify_Shift.lean:584 *)
Theorem CL_Expr_fvarLeaves_shiftFrom:
  !(p:num) (e:CL_Expr) (d:num).
    p <= d ==>
    CL_Expr_WScoped d e ==>
    CL_Expr_fvarLeaves (CL_Expr_shiftFrom p e) = MAP (CL_Expr_shiftLeaf p) (CL_Expr_fvarLeaves e)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_WScoped_def, CL_Expr_shiftFrom_def, CL_Expr_fvarLeaves_def,
        MAP_APPEND] >>
  rpt strip_tac >>
  TRY (metis_tac [])
  >~ [`CL_Expr_fvarLeaves (if _ then CL_Expr_fvar _ _ else _)`] >>
  rename1 `CL_Expr_fvarLeaves (if p <= i then _ else _) = _` >>
  Cases_on `p <= i` >>
  simp [CL_Expr_fvarLeaves_def, CL_Expr_shiftLeaf_def] >>
  TRY (metis_tac []) >>
  CONV_TAC SYM_CONV >> irule CL_Expr_map_shiftLeaf_eq_self >>
  metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped, NOT_LESS_EQUAL, LESS_TRANS]
QED

(* Lean: ConLeche.Expr.contains_map_shiftLeaf  Verify_Shift.lean:626 *)
Theorem CL_Expr_contains_map_shiftLeaf:
  !(p:num) (ls:(num # CL_Expr) list) (l:num # CL_Expr).
    MEM (CL_Expr_shiftLeaf p l) (MAP (CL_Expr_shiftLeaf p) ls) <=> MEM l ls
Proof
  simp [MEM_MAP] >> metis_tac [CL_Expr_shiftLeaf_injective]
QED

(* Lean: ConLeche.Expr.fvarLeaves_all_contains_shiftFrom  Verify_Shift.lean:646 *)
Theorem CL_Expr_fvarLeaves_all_contains_shiftFrom:
  !(p:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    p <= d ==>
    CL_Expr_WScoped d a ==>
    CL_Expr_WScoped d b ==>
    (EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves (CL_Expr_shiftFrom p b)))
       (CL_Expr_fvarLeaves (CL_Expr_shiftFrom p a)) <=>
       EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves b)) (CL_Expr_fvarLeaves a))
Proof
  rpt strip_tac >>
  `!e. CL_Expr_WScoped d e ==>
       CL_Expr_fvarLeaves (CL_Expr_shiftFrom p e) =
       MAP (CL_Expr_shiftLeaf p) (CL_Expr_fvarLeaves e)`
    by metis_tac [CL_Expr_fvarLeaves_shiftFrom] >>
  simp [EVERY_MAP, CL_Expr_contains_map_shiftLeaf]
QED

(* Lean: ConLeche.Expr.shiftFrom_beq  Verify_Shift.lean:660 *)
Theorem CL_Expr_shiftFrom_beq:
  !(p:num) (a:CL_Expr) (b:CL_Expr). CL_Expr_shiftFrom p a = CL_Expr_shiftFrom p b <=> a = b
Proof
  metis_tac [CL_Expr_shiftFrom_injective]
QED
