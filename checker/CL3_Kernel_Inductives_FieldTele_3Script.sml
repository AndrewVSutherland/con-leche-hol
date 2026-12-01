Theory CL3_Kernel_Inductives_FieldTele_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.recIdxOf  Kernel_Inductives_FieldTele.lean:53 *)
Definition CL_recIdxOf_def:
  (CL_recIdxOf : CL_RecFieldKind list -> num list) (ks:CL_RecFieldKind list) =
    FILTER
      (\(i:num).
         CL_List_getD ks i CL_RecFieldKind_ordinary = CL_RecFieldKind_recursive \/
         CL_List_getD ks i CL_RecFieldKind_ordinary = CL_RecFieldKind_reflexive)
      (COUNT_LIST (LENGTH ks))
End

(* Lean: ConLeche.Expr.mkPisOf  Kernel_Inductives_FieldTele.lean:59 *)
Definition CL_Expr_mkPisOf_def:
  (CL_Expr_mkPisOf : CL_Expr list -> CL_Expr -> CL_Expr) [] (body:CL_Expr) = body /\
  (CL_Expr_mkPisOf : CL_Expr list -> CL_Expr -> CL_Expr) ((ty:CL_Expr) :: (bs:CL_Expr list)) (body:CL_Expr) =
    CL_Expr_forallE ty (CL_Expr_mkPisOf bs body)
End
