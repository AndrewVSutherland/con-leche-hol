Theory CL3_Verify_Denote_EnvExtend_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.LitGuardsMono  Verify_Denote_EnvExtend.lean:155 *)
Definition CL_Verify_LitGuardsMono_def:
  (CL_Verify_LitGuardsMono : CL_Env -> CL_Env -> bool) (env0:CL_Env) (env:CL_Env) <=>
    (CL_natLitSupported env0 ==> CL_natLitSupported env) /\
    (CL_strLitSupported env0 ==> CL_strLitSupported env)
End

(* Lean: ConLeche.Verify.litGuardsMono_cons  Verify_Denote_EnvExtend.lean:160 *)
Theorem CL_Verify_litGuardsMono_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_Verify_LitGuardsMono env <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rpt gen_tac >> disch_tac >> simp [CL_Verify_LitGuardsMono_def] >>
  conj_tac >-
    metis_tac [CL_Verify_natLitSupported_cons] >>
  metis_tac [CL_Verify_strLitSupported_cons]
QED
