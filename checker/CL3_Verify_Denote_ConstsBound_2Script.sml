Theory CL3_Verify_Denote_ConstsBound_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Denote CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_Verify_Inductives_NestedRead CLT_Kernel_Level
  CL3_Verify_Denote_ConstsBound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.constsBound_of_constsResolve  Verify_Denote_ConstsBound.lean:202 *)
Theorem CL_Verify_constsBound_of_constsResolve:
  !(env0:CL_Env) (e:CL_Expr). CL_Expr_constsResolve env0 e ==> CL_Verify_ConstsBound env0 e
Proof
  gen_tac >> Induct >>
  fs [CL_Expr_constsResolve_def, CL_Verify_ConstsBound_def] >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.envWF_constsBound  Verify_Denote_ConstsBound.lean:242 *)
Theorem CL_Verify_envWF_constsBound:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       CL_Verify_ConstsBound env (CL_ConstantInfo_toConstantVal c).type /\
       (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
          c = CL_ConstantInfo_defnInfo cv value hint ==> CL_Verify_ConstsBound env value))
Proof
  simp [CL_EnvWF_def] >> rpt strip_tac >>
  `CL_ConstWF env c` by metis_tac [] >>
  irule CL_Verify_constsBound_of_constsResolve >>
  fs [CL_ConstWF_def] >> metis_tac []
QED
