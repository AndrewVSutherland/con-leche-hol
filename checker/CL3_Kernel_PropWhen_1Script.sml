Theory CL3_Kernel_PropWhen_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Name CLT_Kernel_PropWhen CL_T3TeleS
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_PropWhen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PropWhen.holds_ifAllZero  Kernel_PropWhen.lean:49 *)
Theorem CL_PropWhen_holds_ifAllZero:
  !(phi:CL_Name -> num) (ps:CL_Name list).
    CL_PropWhen_holds phi (CL_PropWhen_ifAllZero ps) <=> EVERY (\(n:CL_Name). phi n = 0) ps
Proof
  simp [CL_PropWhen_holds_def]
QED
(* Lean: ConLeche.PropWhen.holds_bindZ_go  Kernel_PropWhen.lean:110 *)
Theorem CL_PropWhen_holds_bindZ_go:
  !(phi:CL_Name -> num) (f:CL_Name -> CL_PropWhen) (ps:CL_Name list).
    CL_PropWhen_holds phi (CL_PropWhen_bindZ_go f ps) <=>
      EVERY (\(n:CL_Name). CL_PropWhen_holds phi (f n)) ps
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_PropWhen_bindZ_go_def, CL_PropWhen_holds_def, CL_PropWhen_holds_inter]
QED
