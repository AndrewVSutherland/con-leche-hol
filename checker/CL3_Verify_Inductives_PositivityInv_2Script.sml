Theory CL3_Verify_Inductives_PositivityInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CL3_Verify_Inductives_PositivityInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem outs_oEL_map[local]:
  !xs n f. oEL n (MAP f xs) = OPTION_MAP f (oEL n xs)
Proof
  Induct_on `xs` >> simp [oEL_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.outs_getD  Verify_Inductives_PositivityInv.lean:259 *)
(* instance [Inhabited β] has no HOL counterpart; d is an explicit argument *)
Theorem CL_outs_getD:
  !(outs:'a list list) (f:'a -> 'b) (c:num) (j:num) (os:'a list) (o':'a).
    oEL c outs = SOME os ==> oEL j os = SOME o' ==>
    !(d:'b). CL_List_getD (CL_List_getD (MAP (\x. MAP f x) outs) c []) j d = f o'
Proof
  rpt strip_tac >> asm_simp_tac std_ss
    [CL_List_getD_def, CL_Option_getD_def, outs_oEL_map, OPTION_MAP_DEF]
QED
