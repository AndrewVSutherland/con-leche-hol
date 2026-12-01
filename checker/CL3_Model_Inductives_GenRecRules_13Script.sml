Theory CL3_Model_Inductives_GenRecRules_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Denote CLT_Verify_Level
  CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_const_depth  Model_Inductives_GenRecRules.lean:734 *)
Theorem CL_Model_denote_const_depth:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (n:CL_Name) (us:CL_Level list).
    CL_Verify_denote acval env phi d (CL_Expr_const n us) =
      CL_Verify_denote acval env phi 0 (CL_Expr_const n us)
Proof
  simp [Once CL_Verify_denote_def] >> simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Model.readLamBs_cross  Model_Inductives_GenRecRules.lean:739 *)
Theorem CL_Model_readLamBs_cross:
  !(env1:CL_Env) (env2:CL_Env) (acv1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acv2:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (P:CL_Expr -> bool).
    (!(d:num) (e:CL_Expr). P e ==> CL_Verify_denote acv1 env1 psi d e = CL_Verify_denote acv2 env2 psi d e) ==>
    (!(j:num) (bs:CL_Expr list).
       (!(b:CL_Expr). MEM b bs ==> P b) ==>
       CL_Model_readLamBs acv1 env1 psi j bs = CL_Model_readLamBs acv2 env2 psi j bs)
Proof
  rpt gen_tac >> strip_tac >> Induct_on ‘bs’ >>
  simp [CL_Model_readLamBs_def] >> rpt strip_tac >> gvs [DISJ_IMP_THM, FORALL_AND_THM]
QED
