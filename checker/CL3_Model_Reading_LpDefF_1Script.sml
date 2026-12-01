Theory CL3_Model_Reading_LpDefF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lpDefF  Model_Reading_LpDefF.lean:33 *)
Definition CL_Model_lpDefF_def:
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_bvar _) <=> T) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_fvar _ _) <=> T) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_sort u) <=>
     CL_Level_allParamsDefined ps u) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_const _ us) <=>
     EVERY (CL_Level_allParamsDefined ps) us) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_app f a) <=>
     CL_Model_lpDefF ps f /\ CL_Model_lpDefF ps a) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_lam t b) <=>
     CL_Model_lpDefF ps t /\ CL_Model_lpDefF ps b) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_forallE t b) <=>
     CL_Model_lpDefF ps t /\ CL_Model_lpDefF ps b) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_letE t v b) <=>
     (CL_Model_lpDefF ps t /\ CL_Model_lpDefF ps v) /\ CL_Model_lpDefF ps b) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_lit _) <=> T) /\
  ((CL_Model_lpDefF : CL_Name list -> CL_Expr -> bool) (ps:CL_Name list) (CL_Expr_proj _ _ e) <=>
     CL_Model_lpDefF ps e)
End
(* Lean: ConLeche.Model.lpDefF_of_allLevelParamsDefined  Model_Reading_LpDefF.lean:51 *)
Theorem CL_Model_lpDefF_of_allLevelParamsDefined:
  !(ps:CL_Name list) (e:CL_Expr). CL_Expr_allLevelParamsDefined ps e ==> CL_Model_lpDefF ps e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_allLevelParamsDefined_def, CL_Model_lpDefF_def] >>
  metis_tac []
QED
(* Lean: ConLeche.Model.lpDefF_instantiate1  Model_Reading_LpDefF.lean:82 *)
Theorem CL_Model_lpDefF_instantiate1:
  !(ps:CL_Name list) (v:CL_Expr).
    CL_Model_lpDefF ps v ==>
    (!(e:CL_Expr) (k:num). CL_Model_lpDefF ps e ==> CL_Model_lpDefF ps (CL_Expr_instantiate1 e v k))
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  rw [CL_Expr_instantiate1_def, CL_Model_lpDefF_def] >>
  fs [CL_Model_lpDefF_def] >> TRY (metis_tac [])
QED
