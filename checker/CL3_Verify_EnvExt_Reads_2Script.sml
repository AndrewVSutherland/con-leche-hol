Theory CL3_Verify_EnvExt_Reads_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CLT_Verify_Inductives_NestedRead CL_Verify_EnvWF_1 CL3_Kernel_CoreDefs_1
  CL3_Verify_EnvExt_Reads_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.res_app  Verify_EnvExt_Reads.lean:147 *)
Theorem CL_Verify_res_app:
  !(env:CL_Env) (f:CL_Expr) (a:CL_Expr).
    CL_Verify_Res env (CL_Expr_app f a) <=> CL_Verify_Res env f /\ CL_Verify_Res env a
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_forall  Verify_EnvExt_Reads.lean:150 *)
Theorem CL_Verify_res_forall:
  !(env:CL_Env) (t:CL_Expr) (b:CL_Expr).
    CL_Verify_Res env (CL_Expr_forallE t b) <=> CL_Verify_Res env t /\ CL_Verify_Res env b
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_lam  Verify_EnvExt_Reads.lean:153 *)
Theorem CL_Verify_res_lam:
  !(env:CL_Env) (t:CL_Expr) (b:CL_Expr).
    CL_Verify_Res env (CL_Expr_lam t b) <=> CL_Verify_Res env t /\ CL_Verify_Res env b
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_let  Verify_EnvExt_Reads.lean:156 *)
Theorem CL_Verify_res_let:
  !(env:CL_Env) (t:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Verify_Res env (CL_Expr_letE t v b) <=>
      CL_Verify_Res env t /\ CL_Verify_Res env v /\ CL_Verify_Res env b
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def, CONJ_ASSOC]
QED
(* Lean: ConLeche.Verify.res_proj  Verify_EnvExt_Reads.lean:160 *)
Theorem CL_Verify_res_proj:
  !(env:CL_Env) (s:CL_Name) (i:num) (e:CL_Expr).
    CL_Verify_Res env (CL_Expr_proj s i e) <=> IS_SOME (CL_Env_findQ env s) /\ CL_Verify_Res env e
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_const  Verify_EnvExt_Reads.lean:164 *)
Theorem CL_Verify_res_const:
  !(env:CL_Env) (n:CL_Name) (us:CL_Level list).
    CL_Verify_Res env (CL_Expr_const n us) <=> IS_SOME (CL_Env_findQ env n)
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_fvar  Verify_EnvExt_Reads.lean:168 *)
Theorem CL_Verify_res_fvar:
  !(env:CL_Env) (i:num) (t:CL_Expr). CL_Verify_Res env (CL_Expr_fvar i t) <=> CL_Verify_Res env t
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_sort  Verify_EnvExt_Reads.lean:171 *)
Theorem CL_Verify_res_sort:
  !(env:CL_Env) (u:CL_Level). CL_Verify_Res env (CL_Expr_sort u)
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_bvar  Verify_EnvExt_Reads.lean:173 *)
Theorem CL_Verify_res_bvar:
  !(env:CL_Env) (i:num). CL_Verify_Res env (CL_Expr_bvar i)
Proof
  simp [CL_Verify_Res_def, CL_Expr_constsResolve_def]
QED
(* Lean: ConLeche.Verify.res_open  Verify_EnvExt_Reads.lean:175 *)
Theorem CL_Verify_res_open:
  !(env:CL_Env) (d:num) (t:CL_Expr) (b:CL_Expr).
    CL_Verify_Res env t ==>
    CL_Verify_Res env b ==>
    CL_Verify_Res env (CL_Expr_instantiate1 b (CL_Expr_fvar d t) 0)
Proof
  metis_tac [CL_Verify_res_instantiate1, CL_Verify_res_fvar]
QED
(* Lean: ConLeche.Verify.res_natLit  Verify_EnvExt_Reads.lean:180 *)
Theorem CL_Verify_res_natLit:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    IS_SOME (CL_Env_findQ env CL_natName) \/
    IS_SOME (CL_Env_findQ env CL_natZeroName) \/
    IS_SOME (CL_Env_findQ env CL_natSuccName) ==>
    (!(n:num). CL_Verify_Res env (CL_Expr_lit (CL_Literal_natVal n)))
Proof
  rw [CL_Verify_StoredFacts_def, CL_Verify_Res_def, CL_Expr_constsResolve_def] >>
  metis_tac []
QED
Theorem stored_find_const_wf:
  !env n ci. CL_Verify_StoredFacts env /\ CL_Env_findQ env n = SOME ci ==>
    CL_ConstWF env ci
Proof
  rw [CL_Verify_StoredFacts_def, CL_EnvWF_def] >> metis_tac [CL_Env_findQ_mem]
QED

(* Lean: ConLeche.Verify.StoredFacts.type  Verify_EnvExt_Reads.lean:186 *)
Theorem CL_Verify_StoredFacts_type:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==> CL_Verify_Res env (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rw [CL_Verify_Res_def] >>
  drule_all stored_find_const_wf >> simp [CL_ConstWF_def]
QED
(* Lean: ConLeche.Verify.StoredFacts.value  Verify_EnvExt_Reads.lean:191 *)
Theorem CL_Verify_StoredFacts_value:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==> CL_Verify_Res env v)
Proof
  rw [CL_Verify_Res_def] >>
  drule_all stored_find_const_wf >> simp [CL_ConstWF_def]
QED
(* Lean: ConLeche.Verify.StoredFacts.rhs  Verify_EnvExt_Reads.lean:196 *)
Theorem CL_Verify_StoredFacts_rhs:
  !(env:CL_Env).
    CL_Verify_StoredFacts env ==>
    (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (r:CL_RecRule).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       MEM r rules ==>
       CL_Verify_Res env r.rhs)
Proof
  rw [CL_Verify_Res_def] >>
  drule_all stored_find_const_wf >> simp [CL_ConstWF_def]
QED
