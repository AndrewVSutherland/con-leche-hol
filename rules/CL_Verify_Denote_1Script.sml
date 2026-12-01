Theory CL_Verify_Denote_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Term_Syntax_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
  CL_Kernel_PropWhen_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_Verify_Level_1 CL_Verify_Level_2
  CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.projNV_liftN  Verify_Denote.lean:134 *)
Theorem CL_Verify_projNV_liftN:
  !i e n k. CL_Term_Term_liftN n (CL_Verify_projNV i e) k =
    CL_Verify_projNV i (CL_Term_Term_liftN n e k)
Proof
  Induct >> simp [CL_Verify_projNV_def, CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Verify.projNV_inst  Verify_Denote.lean:141 *)
Theorem CL_Verify_projNV_inst:
  !i e a k. CL_Term_Term_inst (CL_Verify_projNV i e) a k =
    CL_Verify_projNV i (CL_Term_Term_inst e a k)
Proof
  Induct >> simp [CL_Verify_projNV_def, CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Verify.denoteClosed  Verify_Denote.lean:225 *)
Definition CL_Verify_denoteClosed_def:
  CL_Verify_denoteClosed cval env phi e = CL_Verify_denote cval env phi 0 e
End

(* Lean: ConLeche.Verify.denote_sort  Verify_Denote.lean:239 *)
Theorem CL_Verify_denote_sort:
  !env phi acval d u. CL_Verify_denote acval env phi d (CL_Expr_sort u) =
    SOME (CL_Term_Term_sort (CL_Level_eval phi u))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_fvar  Verify_Denote.lean:244 *)
Theorem CL_Verify_denote_fvar:
  !env phi acval d idx ty. CL_Verify_denote acval env phi d (CL_Expr_fvar idx ty) =
    SOME (CL_Term_Term_bvar (d - 1 - idx))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_bvar  Verify_Denote.lean:250 *)
Theorem CL_Verify_denote_bvar:
  !env phi acval d i. CL_Verify_denote acval env phi d (CL_Expr_bvar i) = NONE
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_const  Verify_Denote.lean:254 *)
Theorem CL_Verify_denote_const:
  !env phi acval d n us ci.
    CL_Env_findQ env n = SOME ci ==>
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
    CL_Verify_denote acval env phi d (CL_Expr_const n us) =
      SOME (acval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_app  Verify_Denote.lean:264 *)
Theorem CL_Verify_denote_app:
  !env phi acval d f a. CL_Verify_denote acval env phi d (CL_Expr_app f a) =
    (case CL_Verify_denote acval env phi d f of
       NONE => NONE
     | SOME fa =>
         (case CL_Verify_denote acval env phi d a of
            NONE => NONE
          | SOME aa => SOME (CL_Term_Term_app fa aa)))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_proj  Verify_Denote.lean:273 *)
Theorem CL_Verify_denote_proj:
  !env phi acval d s i e. CL_Verify_denote acval env phi d (CL_Expr_proj s i e) =
    (case CL_Verify_denote acval env phi d e of
       NONE => NONE
     | SOME ea =>
         (case CL_Env_findProjQ env s i of
            SOME vall => SOME (CL_Verify_projNV (i + 1) ea)
          | NONE => NONE))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_forallE  Verify_Denote.lean:283 *)
Theorem CL_Verify_denote_forallE:
  !env phi acval d ty body. CL_Verify_denote acval env phi d (CL_Expr_forallE ty body) =
    (case CL_Verify_denote acval env phi d ty of
       NONE => NONE
     | SOME ta =>
         (case CL_Verify_denote acval env phi (d + 1)
                 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) of
            NONE => NONE
          | SOME ba => SOME (CL_Term_Term_pi ta ba)))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_lam  Verify_Denote.lean:293 *)
Theorem CL_Verify_denote_lam:
  !env phi acval d ty body. CL_Verify_denote acval env phi d (CL_Expr_lam ty body) =
    (case CL_Verify_denote acval env phi d ty of
       NONE => NONE
     | SOME ta =>
         (case CL_Verify_denote acval env phi (d + 1)
                 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) of
            NONE => NONE
          | SOME ba => SOME (CL_Term_Term_lam ta ba)))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_letE  Verify_Denote.lean:303 *)
Theorem CL_Verify_denote_letE:
  !env phi acval d ty v body. CL_Verify_denote acval env phi d (CL_Expr_letE ty v body) =
    (case CL_Verify_denote acval env phi d ty of
       NONE => NONE
     | SOME _ =>
         (case CL_Verify_denote acval env phi d v of
            NONE => NONE
          | SOME va =>
              (case CL_Verify_denote acval env phi (d + 1)
                      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) of
                 NONE => NONE
               | SOME ba => SOME (CL_Term_Term_letE va ba))))
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_natLit  Verify_Denote.lean:314 *)
Theorem CL_Verify_denote_natLit:
  !env phi acval d n. CL_natLitSupported env ==>
    CL_Verify_denote acval env phi d (CL_Expr_lit (CL_Literal_natVal n)) =
      SOME (CL_Verify_natLitT
        (acval CL_natZeroName (CL_Level_substFn phi [] []))
        (acval CL_natSuccName (CL_Level_substFn phi [] [])) n)
Proof
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.denote_strLit  Verify_Denote.lean:321 *)
Theorem CL_Verify_denote_strLit:
  !env phi acval d s. CL_strLitSupported env ==>
    CL_Verify_denote acval env phi d (CL_Expr_lit (CL_Literal_strVal s)) =
      SOME (CL_Term_Term_app (acval CL_stringOfListName (CL_Level_substFn phi [] []))
        (CL_Verify_charListT
          (CL_Term_Term_app
            (acval CL_listNilName
              (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]))
            (acval CL_charName (CL_Level_substFn phi [] [])))
          (CL_Term_Term_app
            (acval CL_listConsName
              (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero]))
            (acval CL_charName (CL_Level_substFn phi [] [])))
          (acval CL_charOfNatName (CL_Level_substFn phi [] []))
          (acval CL_natZeroName (CL_Level_substFn phi [] []))
          (acval CL_natSuccName (CL_Level_substFn phi [] [])) s))
Proof
  simp [Once CL_Verify_denote_def]
QED
