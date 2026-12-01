Theory CL3_Verify_PropWhen_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropWhen CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_PropWhen_1 CL_Verify_Level_1 CL_Kernel_PropWhen_1 CL3_Kernel_PropWhen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Level.isAlwaysZero_of_eval  Verify_PropWhen.lean:84 *)
Theorem CL_Level_isAlwaysZero_of_eval:
  !(s:CL_Level). (!(psi:CL_Name -> num). CL_Level_eval psi s = 0) ==> CL_Level_isAlwaysZero s
Proof
  rpt strip_tac >>
  `CL_PropWhen_holds (\n. 1) (CL_Level_zeronessOf s)` by
    simp [CL_PropWhen_zeronessOf_sound] >>
  Cases_on `CL_Level_zeronessOf s` >>
  gvs [CL_Level_isAlwaysZero_def, CL_PropWhen_holds_def] >>
  Cases_on `l` >> gvs []
QED

(* Lean: ConLeche.Level.holds_substPW  Verify_PropWhen.lean:194 *)
Theorem CL_Level_holds_substPW:
  !(phi:CL_Name -> num) (ks:CL_Name list) (vs:CL_Level list) (pw:CL_PropWhen).
    CL_PropWhen_holds phi (CL_Level_substPW ks vs pw) <=> CL_PropWhen_holds (CL_Level_substFn phi ks vs) pw
Proof
  rpt gen_tac >> Cases_on `pw` >>
  simp [CL_Level_substPW_def, CL_PropWhen_bindZ_def, CL_PropWhen_holds_def] >>
  Induct_on `l` >>
  simp [CL_PropWhen_bindZ_go_def, CL_PropWhen_holds_def,
        CL_PropWhen_holds_inter, CL_PropWhen_zeronessOf_sound,
        CL_Level_eval_subst_go]
QED
