Theory CL3_Verify_Inductives_BlockInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockinv_oEL_map[local]:
  !l i f. oEL i (MAP f l) = OPTION_MAP f (oEL i l)
Proof
  Induct >> simp [oEL_def] >> Cases_on `i` >> simp [oEL_def]
QED

(* Lean: ConLeche.getD_map_congr  Verify_Inductives_BlockInv.lean:521 *)
(* The Inhabited instance is the quantified default dflt (any instance gives some default). *)
Theorem CL_getD_map_congr:
  !(dflt:'a) (f:'a -> 'b) (l:'a list) (l':'a list).
    MAP f l = MAP f l' ==>
    !i. f (CL_List_getD l i dflt) = f (CL_List_getD l' i dflt)
Proof
  rpt strip_tac >>
  `OPTION_MAP f (oEL i l) = OPTION_MAP f (oEL i l')` by
    (simp [GSYM blockinv_oEL_map]) >>
  Cases_on `oEL i l` >> Cases_on `oEL i l'` >>
  gvs [CL_List_getD_def, CL_Option_getD_def]
QED
