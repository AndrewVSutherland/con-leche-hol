Theory CL3_Verify_Level_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.isEquiv_of_beq  Verify_Level.lean:189 *)
Theorem CL_Level_isEquiv_of_beq:
  !(l:CL_Level) (r:CL_Level). l = r ==> CL_Level_isEquiv l r = SOME T
Proof
  simp [CL_Level_isEquiv_def]
QED

(* Lean: ConLeche.Level.substFn_map_param  Verify_Level.lean:285 *)
Theorem CL_Level_substFn_map_param:
  !(phi:CL_Name -> num) (ks:CL_Name list) (p:CL_Name).
    CL_Level_substFn phi ks (MAP CL_Level_param ks) p = phi p
Proof
  gen_tac >> Induct_on `ks` >>
  simp [CL_Level_substFn_def, CL_Level_eval_def] >>
  rw []
QED

(* Lean: ConLeche.Level.substFn_param_self  Verify_Level.lean:355 *)
Theorem CL_Level_substFn_param_self:
  !(phi:CL_Name -> num) (ks:CL_Name list). CL_Level_substFn phi ks (MAP CL_Level_param ks) = phi
Proof
  simp [FUN_EQ_THM, CL_Level_substFn_map_param]
QED
