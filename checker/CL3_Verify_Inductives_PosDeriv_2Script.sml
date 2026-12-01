Theory CL3_Verify_Inductives_PosDeriv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CL3_Verify_Inductives_PosDeriv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.headD_mem_of_ne_nil  Verify_Inductives_PosDeriv.lean:206 *)
(* Inhabited α instance rendered as an explicit default value d (any d: Lean's instance is arbitrary) *)
Theorem CL_headD_mem_of_ne_nil:
  !(d:'a) (l:'a list). l <> [] ==> MEM (CL_List_headD l d) l
Proof
  gen_tac >> Cases >> simp [CL_List_headD_def]
QED
