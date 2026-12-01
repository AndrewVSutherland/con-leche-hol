Theory CL3_Model_IndReduct_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Verify_Denote_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_mkAppN_of  Model_IndReduct.lean:36 *)
Theorem CL_Model_denote_mkAppN_of:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (e:CL_Expr) (ea:CL_Term_Term) (vs:CL_Term_Term list).
    CL_Verify_denote acval env phi d e = SOME ea ==>
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    CL_Verify_denote acval env phi d (CL_Expr_mkAppN e ass) = SOME (CL_Term_Term_mkAppN ea vs)
Proof
  ntac 4 gen_tac >>
  Induct >-
    simp [Once CL_Verify_DenoteSpine_cases, CL_Expr_mkAppN_def,
          CL_Term_Term_mkAppN_def] >>
  rw [Once CL_Verify_DenoteSpine_cases, CL_Expr_mkAppN_def,
      CL_Term_Term_mkAppN_def] >>
  gvs [CL_Term_Term_mkAppN_def] >>
  first_x_assum irule >>
  simp [CL_Verify_denote_app]
QED
