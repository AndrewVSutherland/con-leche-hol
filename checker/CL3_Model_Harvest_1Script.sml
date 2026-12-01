Theory CL3_Model_Harvest_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natLitSupported_cons_back  Model_Harvest.lean:57 *)
Theorem CL_Model_natLitSupported_cons_back:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    (!(cv:CL_ConstantVal) (mI:CL_IndCaps). c0 <> CL_ConstantInfo_indInfo cv mI) /\
    (!(cv:CL_ConstantVal) (a:num) (b:num) (iT:CL_Name). c0 <> CL_ConstantInfo_ctorInfo cv a b iT) ==>
    CL_natLitSupported <| consts := (c0 :: env.consts) ; tables := env.tables |> ==>
    CL_natLitSupported env
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_natLitSupported_def, CL_Env_findQ_def, FIND_thm] >>
  Cases_on `c0` >> fs [] >>
  rpt IF_CASES_TAC >> gvs [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def]
QED
