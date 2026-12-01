Theory CL3_Model_Inductives_BlockCover_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.find?_append  Model_Inductives_BlockCover.lean:39 *)
(* Option.or a b is OPTION_CHOICE a b (SOME x => SOME x | NONE => b) *)
Theorem CL_Model_findQ_append:
  !(new:CL_ConstantInfo list) (env:CL_Env) (n:CL_Name).
    CL_Env_findQ <| consts := (new ++ env.consts) ; tables := env.tables |> n =
      OPTION_CHOICE (FIND (\(x:CL_ConstantInfo). CL_ConstantInfo_name x = n) new) (CL_Env_findQ env n)
Proof
  Induct_on `new` >> simp [CL_Env_findQ_def, FIND_thm, OPTION_CHOICE_def] >>
  rw [] >> first_x_assum (qspecl_then [`env`, `n`] mp_tac) >>
  Cases_on `FIND (\x. CL_ConstantInfo_name x = n) new` >>
  simp [CL_Env_findQ_def, OPTION_CHOICE_def]
QED
