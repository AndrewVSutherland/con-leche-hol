Theory CL3_Verify_Cached_GuardsC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Cached_GuardsC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.leavesEr  Verify_Cached_GuardsC.lean:179 *)
Definition CL_Expr_leavesEr_def:
  (CL_Expr_leavesEr : (num # CL_Expr) list -> (num # CL_Expr) list) (xs:(num # CL_Expr) list) =
    MAP (\(l:num # CL_Expr). (FST l, SND l)) xs
End

(* Lean: ConLeche.Expr.leavesEr_cons  Verify_Cached_GuardsC.lean:185 *)
Theorem CL_Expr_leavesEr_cons:
  !(idx:num) (ty:CL_Expr) (xs:(num # CL_Expr) list).
    CL_Expr_leavesEr ((idx, ty) :: xs) = (idx, ty) :: CL_Expr_leavesEr xs
Proof
  simp [CL_Expr_leavesEr_def]
QED

(* Lean: ConLeche.Expr.SeenInv  Verify_Cached_GuardsC.lean:203 *)
Definition CL_Expr_SeenInv_def:
  (CL_Expr_SeenInv : (CL_Expr -> bool) -> (num # CL_Expr) list -> (CL_Expr |-> unit) -> bool)
    (G:CL_Expr -> bool)
    (acc:(num # CL_Expr) list)
    (seen:(CL_Expr |-> unit)) <=>
    !(k:CL_Expr) (u:unit).
      FLOOKUP seen k = SOME u ==>
      (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves k) ==> MEM l (CL_Expr_leavesEr acc)) \/ G k
End

(* Lean: ConLeche.Expr.SeenInv.empty  Verify_Cached_GuardsC.lean:209 *)
Theorem CL_Expr_SeenInv_empty:
  !(G:CL_Expr -> bool) (acc:(num # CL_Expr) list). CL_Expr_SeenInv G acc FEMPTY
Proof
  simp [CL_Expr_SeenInv_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.Expr.SeenInv.mono  Verify_Cached_GuardsC.lean:214 *)
Theorem CL_Expr_SeenInv_mono:
  !(G:CL_Expr -> bool) (G':CL_Expr -> bool) (acc:(num # CL_Expr) list) (acc':(num # CL_Expr) list) (seen:(CL_Expr |-> unit)).
    CL_Expr_SeenInv G acc seen ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_leavesEr acc) ==> MEM l (CL_Expr_leavesEr acc')) ==>
    (!(y:CL_Expr). G y ==> G' y) ==>
    CL_Expr_SeenInv G' acc' seen
Proof
  simp [CL_Expr_SeenInv_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.SeenInv.insertGray  Verify_Cached_GuardsC.lean:225 *)
Theorem CL_Expr_SeenInv_insertGray:
  !(G:CL_Expr -> bool) (acc:(num # CL_Expr) list) (seen:(CL_Expr |-> unit)).
    CL_Expr_SeenInv G acc seen ==>
    (!(e:CL_Expr). CL_Expr_SeenInv (\(y:CL_Expr). G y \/ y = e) acc (seen |+ (e, ())))
Proof
  simp [CL_Expr_SeenInv_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  Cases_on `k = e` >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Expr.SeenInv.dropGray  Verify_Cached_GuardsC.lean:240 *)
Theorem CL_Expr_SeenInv_dropGray:
  !(G:CL_Expr -> bool) (acc:(num # CL_Expr) list) (seen:(CL_Expr |-> unit)) (e:CL_Expr).
    CL_Expr_SeenInv (\(y:CL_Expr). G y \/ y = e) acc seen ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM l (CL_Expr_leavesEr acc)) ==>
    CL_Expr_SeenInv G acc seen
Proof
  simp [CL_Expr_SeenInv_def] >> metis_tac []
QED
