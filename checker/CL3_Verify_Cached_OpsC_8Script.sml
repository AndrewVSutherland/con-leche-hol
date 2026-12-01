Theory CL3_Verify_Cached_OpsC_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality take_reversed_suffix:
  !s (xs:'a list). TAKE (LENGTH xs - s) (REVERSE xs) = REVERSE (DROP s xs)
Proof
  rpt gen_tac >>
  `REVERSE xs = REVERSE (DROP s xs) ++ REVERSE (TAKE s xs)` by
    metis_tac [TAKE_DROP, REVERSE_APPEND] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp [TAKE_APPEND1]
QED

(* Lean: ConLeche.Expr.instantiateRevRange_spec  Verify_Cached_OpsC.lean:572 *)
Theorem CL_Expr_instantiateRevRange_spec:
  !(e:CL_Expr) (vs:CL_Expr list) (s:num) (n:num) (d:num).
    CL_Expr_instantiateRevRange e vs s n d =
      CL_Expr_instantiateList e (REVERSE (TAKE (n - s) (DROP s vs))) d
Proof
  rpt gen_tac >>
  rewrite_tac [CL_Expr_instantiateRevRange_def, LET_THM] >>
  qabbrev_tac `m = MIN n (LENGTH vs)` >>
  `m <= LENGTH vs` by simp [Abbr `m`, MIN_LE] >>
  `TAKE (n - s) (DROP s vs) = DROP s (TAKE m vs)` by
    (`TAKE m vs = TAKE n vs` by
       (rw [Abbr `m`, MIN_DEF] >> simp [TAKE_LENGTH_TOO_LONG] >>
        `LENGTH vs <= n` by decide_tac >> simp [TAKE_LENGTH_TOO_LONG]) >>
     metis_tac [DROP_TAKE]) >>
  pop_assum SUBST1_TAC >>
  Cases_on `m - s = 0` >-
    simp [DROP_TAKE, CL_Expr_instantiateList_nil] >>
  Cases_on `CL_Expr_bvarB e <= d` >-
    (`CL_Expr_looseBVarsBounded d e` by metis_tac [CL_Expr_bvarB_le] >>
     simp [CL_Expr_instantiateList_eq_self]) >>
  `LENGTH (TAKE m vs) = m` by simp [LENGTH_TAKE_EQ] >>
  `m - s <= LENGTH (REVERSE (TAKE m vs))` by simp [] >>
  `TAKE (m - s) (REVERSE (TAKE m vs)) = REVERSE (DROP s (TAKE m vs))` by
    metis_tac [take_reversed_suffix] >>
  simp [CL_Expr_instantiateRevP_eq, CL_Expr_instantiateListP_spec]
QED
