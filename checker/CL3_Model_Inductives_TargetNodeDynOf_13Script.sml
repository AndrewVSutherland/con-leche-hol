Theory CL3_Model_Inductives_TargetNodeDynOf_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
  CL3_Model_Inductives_TargetNodeDynOf_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.canonPars_of_open  Model_Inductives_TargetNodeDynOf.lean:1206 *)
Theorem CL_Model_canonPars_of_open:
  !(n:num) (e:CL_Expr) (fvs:CL_Expr list) (rest:CL_Expr).
    CL_openPisAtFvars n e 0 = SOME (fvs, rest) ==>
    CL_ScB 0 e ==>
    (LENGTH fvs = n /\
     (!(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty))) /\
    (!(x:CL_Expr). MEM x fvs ==> CL_ScB n x)
Proof
  rpt gen_tac >> rpt strip_tac >>
  drule_all CL_ScB_openPis >> strip_tac >> gvs [] >>
  rpt strip_tac
  >- (first_x_assum drule >> strip_tac >> gvs [] >> metis_tac [])
  >- (gvs [MEM_EL] >>
      rename1 `k < LENGTH fvs` >>
      first_x_assum (qspecl_then [`k`, `EL k fvs`] mp_tac) >>
      simp [oEL_THM] >> strip_tac >> gvs [] >>
      irule CL_ScB_fvar >> simp [])
QED
