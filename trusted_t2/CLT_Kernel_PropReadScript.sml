Theory CLT_Kernel_PropRead
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_PropWhen
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.peelPis  ConLeche/Kernel/PropRead.lean:39-45 *)
Definition CL_Expr_peelPis_def:
  CL_Expr_peelPis 0 e = SOME e /\
  CL_Expr_peelPis (SUC k) (CL_Expr_forallE _ b) = CL_Expr_peelPis k b /\
  CL_Expr_peelPis (SUC _) _ = NONE
End

(* Lean: ConLeche.Expr.binderDom  ConLeche/Kernel/PropRead.lean:47-52 *)
Definition CL_Expr_binderDom_def:
  CL_Expr_binderDom 0 (CL_Expr_forallE A _) = SOME A /\
  CL_Expr_binderDom (SUC k) (CL_Expr_forallE _ b) = CL_Expr_binderDom k b /\
  CL_Expr_binderDom _ _ = NONE
End

(* Lean: ConLeche.Expr.numArgs  ConLeche/Kernel/PropRead.lean:54-57 *)
Definition CL_Expr_numArgs_def:
  CL_Expr_numArgs (CL_Expr_app f _) = CL_Expr_numArgs f + 1 /\
  CL_Expr_numArgs _ = 0
End

(* Lean: ConLeche.lamProj?  ConLeche/Kernel/PropRead.lean:69-75 *)
Definition CL_lamProjQ_def:
  CL_lamProjQ k (CL_Expr_lam _ b) = CL_lamProjQ (k + 1) b /\
  CL_lamProjQ k (CL_Expr_bvar j) = (if j < k then SOME (k, j) else NONE) /\
  CL_lamProjQ _ _ = NONE
End

(* Lean: ConLeche.PropWhen.isProp  ConLeche/Kernel/PropRead.lean:196-200 *)
Definition CL_PropWhen_isProp_def:
  (CL_PropWhen_isProp (CL_PropWhen_ifAllZero []) <=> T) /\
  (CL_PropWhen_isProp _ <=> F)
End

(* Lean: ConLeche.residualPW  ConLeche/Kernel/PropRead.lean:61-67 *)
Definition CL_residualPW_def:
  CL_residualPW (SOME (CL_Expr_sort u)) = SOME (CL_Level_zeronessOf u) /\
  CL_residualPW _ = NONE
End

(* Lean: ConLeche.unwrapIdDefs  ConLeche/Kernel/PropRead.lean:77-95 *)
Definition CL_unwrapIdDefs_def:
  CL_unwrapIdDefs findQ 0 e = e /\
  CL_unwrapIdDefs findQ (SUC fuel) e =
    (case CL_Expr_getAppFn e of
       CL_Expr_const c _ =>
           (case findQ c of
              SOME (CL_ConstantInfo_defnInfo _ v _) =>
                  (case CL_lamProjQ 0 v of
                     SOME (k, j) =>
                         (let args = CL_Expr_getAppArgs e in
                          if k <= LENGTH args /\ LENGTH args = k then
                            CL_unwrapIdDefs findQ fuel (CL_List_getD args (k - 1 - j) e)
                          else
                            e)
                   | NONE => e)
            | _ => e)
     | _ => e)
End

(* Lean: ConLeche.peelPisW  ConLeche/Kernel/PropRead.lean:97-104 *)
Definition CL_peelPisW_def:
  CL_peelPisW findQ 0 e = SOME (CL_unwrapIdDefs findQ 4 e) /\
  CL_peelPisW findQ (SUC k) (CL_Expr_forallE _ b) = CL_peelPisW findQ k b /\
  CL_peelPisW findQ (SUC k) e =
    (case CL_unwrapIdDefs findQ 4 e of CL_Expr_forallE _ b => CL_peelPisW findQ k b | _ => NONE)
End

(* Lean: ConLeche.headTypePW  ConLeche/Kernel/PropRead.lean:106-129 *)
Definition CL_headTypePW_def:
  CL_headTypePW findQ root d (CL_Expr_const II us) n =
    (case findQ II of
       SOME ci =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            if LENGTH us = LENGTH cv.levelParams then
              OPTION_MAP (CL_Level_substPW cv.levelParams us) (CL_residualPW (CL_peelPisW findQ n cv.type))
            else
              NONE)
     | NONE => NONE) /\
  CL_headTypePW findQ root d (CL_Expr_fvar _ ty) n = CL_residualPW (CL_peelPisW findQ n ty) /\
  CL_headTypePW findQ root d (CL_Expr_bvar i) n =
    (if i < d then
       case CL_Expr_binderDom (d - 1 - i) root of
         SOME D => CL_residualPW (CL_peelPisW findQ n D)
       | NONE => NONE
     else
       NONE) /\
  CL_headTypePW findQ root d _ _ = NONE
End

(* Lean: ConLeche.typeSortPWGo  ConLeche/Kernel/PropRead.lean:131-138 *)
Definition CL_typeSortPWGo_def:
  CL_typeSortPWGo findQ root (CL_Expr_forallE _ b) d = CL_typeSortPWGo findQ root b (d + 1) /\
  CL_typeSortPWGo findQ root (CL_Expr_sort _) _ = SOME CL_PropWhen_never /\
  CL_typeSortPWGo findQ root R d = CL_headTypePW findQ root d (CL_Expr_getAppFn R) (CL_Expr_numArgs R)
End

(* Lean: ConLeche.typeSortPW  ConLeche/Kernel/PropRead.lean:140-148 *)
Definition CL_typeSortPW_def:
  CL_typeSortPW findQ TT = CL_typeSortPWGo findQ TT TT 0
End

(* Lean: ConLeche.headProofPW  ConLeche/Kernel/PropRead.lean:150-180 *)
Definition CL_headProofPW_def:
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_const c us) =
    (case findQ c of
       SOME ci =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            if LENGTH us = LENGTH cv.levelParams then
              OPTION_MAP (CL_Level_substPW cv.levelParams us) (CL_typeSortPW findQ cv.type)
            else
              NONE)
     | NONE => NONE) /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_fvar _ ty) =
    CL_typeSortPW findQ ty /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_sort _) = SOME CL_PropWhen_never /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_forallE _ _) =
    SOME CL_PropWhen_never /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_lit _) = SOME CL_PropWhen_never /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_proj SS i _) =
    (case findTableQ SS of
       SOME (tbl:CL_ProjTable) =>
           (if i < tbl.numFields then
              case CL_typeSortPW findQ (CL_ProjTable_entry tbl i).body of
                SOME pw => (if CL_PropWhen_isNever pw then SOME pw else NONE)
              | NONE => NONE
            else
              NONE)
     | NONE => NONE) /\
  CL_headProofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) _ = NONE
End

(* Lean: ConLeche.proofPW  ConLeche/Kernel/PropRead.lean:182-194 *)
Definition CL_proofPW_def:
  CL_proofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_lam _ b) =
    CL_proofPW findQ findTableQ b /\
  CL_proofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_letE _ _ b) =
    CL_proofPW findQ findTableQ b /\
  CL_proofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) (CL_Expr_app f _) =
    CL_proofPW findQ findTableQ f /\
  CL_proofPW findQ (findTableQ:CL_Name -> CL_ProjTable option) h = CL_headProofPW findQ findTableQ h
End

(* Lean: ConLeche.isProofFast  ConLeche/Kernel/PropRead.lean:210-216 *)
Definition CL_isProofFast_def:
  CL_isProofFast findQ (findTableQ:CL_Name -> CL_ProjTable option) a <=>
    case CL_proofPW findQ findTableQ a of SOME pw => CL_PropWhen_isProp pw | NONE => F
End
