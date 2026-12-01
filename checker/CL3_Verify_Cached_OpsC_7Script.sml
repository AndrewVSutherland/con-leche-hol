Theory CL3_Verify_Cached_OpsC_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Cached_ExprNodes
  CLT3_Kernel_Expr CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem el_reverse_prefix:
  !(vs:'a list) n j. n <= LENGTH vs /\ j < n ==>
    EL j (REVERSE (TAKE n vs)) = EL (n - 1 - j) vs
Proof
  rpt strip_tac >>
  `j < LENGTH (TAKE n vs)` by simp [LENGTH_TAKE] >>
  qpat_x_assum `j < LENGTH (TAKE n vs)`
    (mp_tac o MATCH_MP (SPEC_ALL EL_REVERSE)) >>
  simp [LENGTH_TAKE] >> disch_then SUBST1_TAC >>
  `PRE (n - j) = n - 1 - j` by decide_tac >>
  `PRE (n - j) < n` by decide_tac >>
  simp [EL_TAKE]
QED

(* Lean: ConLeche.Expr.instantiateRevP_eq  Verify_Cached_OpsC.lean:467 *)
(* Array.extract s n = TAKE (n - s) (DROP s vs) (Array = list) *)
Theorem CL_Expr_instantiateRevP_eq:
  !(vs:CL_Expr list) (n:num). n <= LENGTH vs ==>
    !(k:num) (e:CL_Expr) (d:num).
      CL_Expr_instantiateRevP vs n e k d =
        CL_Expr_instantiateListP (REVERSE (TAKE (n - 0) (DROP 0 vs))) e k d
Proof
  rpt gen_tac >> disch_tac >> simp [] >>
  ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> disch_tac >> Induct >>
  ONCE_REWRITE_TAC [CL_Expr_instantiateRevP_def] >>
  ONCE_REWRITE_TAC [CL_Expr_instantiateListP_def] >>
  simp [LENGTH_TAKE, el_reverse_prefix] >>
  rw [] >> gvs [el_reverse_prefix]
QED
