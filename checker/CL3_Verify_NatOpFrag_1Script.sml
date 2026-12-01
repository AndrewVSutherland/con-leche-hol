Theory CL3_Verify_NatOpFrag_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names CL3_Verify_Denote_SubstConst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natFragOk  Verify_NatOpFrag.lean:26 *)
Definition CL_Verify_natFragOk_def:
  ((CL_Verify_natFragOk : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) (CL_Expr_sort _) <=>
     T) /\
  ((CL_Verify_natFragOk : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) (CL_Expr_fvar i ty) <=>
     (i = 0 \/ i = 1) /\ ty = CL_Expr_const CL_natName []) /\
  ((CL_Verify_natFragOk : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name)
     (CL_Expr_const n us) <=>
     n = c /\ NULL us \/
     (case CL_Env_findQ env n of
        SOME (ci:CL_ConstantInfo) => LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams
      | NONE => F)) /\
  ((CL_Verify_natFragOk : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) (CL_Expr_app f a) <=>
     CL_Verify_natFragOk env c f /\ CL_Verify_natFragOk env c a) /\
  ((CL_Verify_natFragOk : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) _ <=> F)
End

(* Lean: ConLeche.Verify.shallowE_of_natFragOk  Verify_NatOpFrag.lean:44 *)
Theorem CL_Verify_shallowE_of_natFragOk:
  !(env:CL_Env) (c:CL_Name) (e:CL_Expr). CL_Verify_natFragOk env c e ==> CL_Verify_shallowE e
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Verify_natFragOk_def, CL_Verify_shallowE_def]
QED

(* Lean: ConLeche.Verify.storedNoLevels  Verify_NatOpFrag.lean:65 *)
Definition CL_Verify_storedNoLevels_def:
  (CL_Verify_storedNoLevels : CL_Env -> CL_Name -> bool) (env:CL_Env) (n:CL_Name) <=>
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) => NULL (CL_ConstantInfo_toConstantVal ci).levelParams
    | NONE => F
End

(* Lean: ConLeche.Verify.natFragOk_const  Verify_NatOpFrag.lean:71 *)
Theorem CL_Verify_natFragOk_const:
  !(env:CL_Env) (c:CL_Name) (n:CL_Name).
    CL_Verify_storedNoLevels env n ==> CL_Verify_natFragOk env c (CL_Expr_const n [])
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env n` >>
  simp [CL_Verify_storedNoLevels_def, CL_Verify_natFragOk_def, NULL_EQ]
QED

(* Lean: ConLeche.Verify.natFragOk_self  Verify_NatOpFrag.lean:84 *)
Theorem CL_Verify_natFragOk_self:
  !(env:CL_Env) (c:CL_Name). CL_Verify_natFragOk env c (CL_Expr_const c [])
Proof
  simp [CL_Verify_natFragOk_def]
QED
