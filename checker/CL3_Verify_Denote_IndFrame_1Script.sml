Theory CL3_Verify_Denote_IndFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CL_Kernel_ExprOps_1
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.map_range_getD  Verify_Denote_IndFrame.lean:25 *)
(* Inhabited instance binder: the instance is its `default` element, a universally quantified value (first, as in Lean) *)
Theorem CL_Verify_map_range_getD:
  !(dflt:'a) (xs:'a list) (g:'a -> 'b).
    MAP (\l. g (CL_List_getD xs l dflt)) (COUNT_LIST (LENGTH xs)) = MAP g xs
Proof
  simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST] >>
  rw [] >>
  simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST,
        CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED
