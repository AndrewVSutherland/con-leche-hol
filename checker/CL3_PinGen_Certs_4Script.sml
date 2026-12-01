Theory CL3_PinGen_Certs_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_PinGen_Certs_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.twoMul  PinGen_Certs.lean:398 *)
Theorem CL_PinGen_twoMul:
  !(v:num). v + v = 2 * v
Proof
  gen_tac >> ACCEPT_TAC (SYM (Q.SPEC `v` TIMES2))
QED

(* Lean: ConLeche.PinGen.divAddMod  PinGen_Certs.lean:402 *)
Theorem CL_PinGen_divAddMod:
  !(v:num). 2 * (v DIV 2) + v MOD 2 = v
Proof
  gen_tac >>
  ONCE_REWRITE_TAC [Q.SPECL [`2`, `v DIV 2`] MULT_COMM] >>
  ACCEPT_TAC (SYM (CONJUNCT1
    (Q.SPEC `v` (MP (Q.SPEC `2` DIVISION) (EQT_ELIM (EVAL ``0 < (2:num)``))))))
QED
