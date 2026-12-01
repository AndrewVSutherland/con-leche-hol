Theory CLT_Verify_Denote
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Level
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natLitT  ConLeche/Verify/Denote.lean:103-112 *)
Definition CL_Verify_natLitT_def:
  CL_Verify_natLitT zv sv 0 = zv /\
  CL_Verify_natLitT zv sv (SUC n) = CL_Term_Term_app sv (CL_Verify_natLitT zv sv n)
End

(* Lean: ConLeche.Verify.charListT  ConLeche/Verify/Denote.lean:114-119 *)
Definition CL_Verify_charListT_def:
  CL_Verify_charListT nilV consV ofNatV zv sv [] = nilV /\
  CL_Verify_charListT nilV consV ofNatV zv sv (c :: cs) =
    CL_Term_Term_app
      (CL_Term_Term_app consV (CL_Term_Term_app ofNatV (CL_Verify_natLitT zv sv (CL_Char_toNat c))))
      (CL_Verify_charListT nilV consV ofNatV zv sv cs)
End

(* Lean: ConLeche.Verify.levelParamsAt  ConLeche/Verify/Denote.lean:121-125 *)
Definition CL_Verify_levelParamsAt_def:
  CL_Verify_levelParamsAt env n =
    case CL_Env_findQ env n of SOME ci => (CL_ConstantInfo_toConstantVal ci).levelParams | NONE => []
End

(* Lean: ConLeche.Verify.projNV  ConLeche/Verify/Denote.lean:127-132 *)
Definition CL_Verify_projNV_def:
  CL_Verify_projNV 0 e = CL_Term_Term_fst e /\
  CL_Verify_projNV (SUC i) e = CL_Verify_projNV i (CL_Term_Term_snd e)
End

(* Lean: ConLeche.Expr.sizeB_instantiate1 (a lemma, needed by the termination proofs of denote and IOHered) *)
Theorem CLT_sizeB_instantiate1:
  !b v k. CL_Expr_sizeB v = 1 ==> CL_Expr_sizeB (CL_Expr_instantiate1 b v k) = CL_Expr_sizeB b
Proof
  Induct >> rw [CL_Expr_instantiate1_def, CL_Expr_sizeB_def]
QED

(* Lean: ConLeche.Verify.denote  ConLeche/Verify/Denote.lean:148-223 *)
Definition CL_Verify_denote_def:
  CL_Verify_denote cval env phi _ (CL_Expr_sort u) = SOME (CL_Term_Term_sort (CL_Level_eval phi u)) /\
  CL_Verify_denote cval env phi d (CL_Expr_fvar idx _) = SOME (CL_Term_Term_bvar (d - 1 - idx)) /\
  CL_Verify_denote cval env phi _ (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       SOME ci =>
           (if LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams then
              SOME (cval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us))
            else
              NONE)
     | NONE => NONE) /\
  CL_Verify_denote cval env phi d (CL_Expr_forallE ty body) =
    (case CL_Verify_denote cval env phi d ty of
       NONE => NONE
     | SOME A =>
           (case CL_Verify_denote cval env phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) of
              NONE => NONE
            | SOME B => SOME (CL_Term_Term_pi A B))) /\
  CL_Verify_denote cval env phi d (CL_Expr_lam ty body) =
    (case CL_Verify_denote cval env phi d ty of
       NONE => NONE
     | SOME A =>
           (case CL_Verify_denote cval env phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) of
              NONE => NONE
            | SOME b => SOME (CL_Term_Term_lam A b))) /\
  CL_Verify_denote cval env phi d (CL_Expr_app f a) =
    (case CL_Verify_denote cval env phi d f of
       NONE => NONE
     | SOME vf =>
           (case CL_Verify_denote cval env phi d a of
              NONE => NONE
            | SOME va => SOME (CL_Term_Term_app vf va))) /\
  CL_Verify_denote cval env phi d (CL_Expr_letE ty v b) =
    (case CL_Verify_denote cval env phi d ty of
       NONE => NONE
     | SOME _ =>
           (case CL_Verify_denote cval env phi d v of
              NONE => NONE
            | SOME vv =>
                  (case CL_Verify_denote cval env phi (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) of
                     NONE => NONE
                   | SOME B => SOME (CL_Term_Term_letE vv B)))) /\
  CL_Verify_denote cval env phi d (CL_Expr_proj sn i e) =
    (case CL_Verify_denote cval env phi d e of
       NONE => NONE
     | SOME ve =>
           (case CL_Env_findProjQ env sn i of SOME _ => SOME (CL_Verify_projNV (i + 1) ve) | NONE => NONE)) /\
  CL_Verify_denote cval env phi _ (CL_Expr_lit (CL_Literal_natVal n)) =
    (if CL_natLitSupported env then
       SOME
         (CL_Verify_natLitT (cval CL_natZeroName (CL_Level_substFn phi [] []))
            (cval CL_natSuccName (CL_Level_substFn phi [] []))
            n)
     else
       NONE) /\
  CL_Verify_denote cval env phi _ (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitSupported env then
       SOME
         (CL_Term_Term_app (cval CL_stringOfListName (CL_Level_substFn phi [] []))
            (CL_Verify_charListT
               (CL_Term_Term_app
                  (cval CL_listNilName
                     (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]))
                  (cval CL_charName (CL_Level_substFn phi [] [])))
               (CL_Term_Term_app
                  (cval CL_listConsName
                     (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero]))
                  (cval CL_charName (CL_Level_substFn phi [] [])))
               (cval CL_charOfNatName (CL_Level_substFn phi [] []))
               (cval CL_natZeroName (CL_Level_substFn phi [] []))
               (cval CL_natSuccName (CL_Level_substFn phi [] []))
               s))
     else
       NONE) /\
  CL_Verify_denote cval env phi _ _ = NONE
Termination
  WF_REL_TAC ‘measure (\(cval, env, phi, d, e). CL_Expr_sizeB e)’ >>
  rw [CL_Expr_sizeB_def, CLT_sizeB_instantiate1]
End
