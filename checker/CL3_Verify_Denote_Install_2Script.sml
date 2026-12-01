Theory CL3_Verify_Denote_Install_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Denote_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.acvalWith_params  Verify_Denote_Install.lean:269 *)
Theorem CL_Verify_acvalWith_params:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
    (!(m:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env m = SOME ci ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
          acval m psi1 = acval m psi2)) ==>
    (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
       (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==> psi1 p = psi2 p) ==>
       A psi1 = A psi2) ==>
    (!(m:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |> m = SOME ci ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
          CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A m psi1 =
            CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A m psi2))
Proof
  simp [CL_Env_findQ_def, FIND_thm, CL_Verify_acvalWith_def] >>
  rpt gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  Cases_on `CL_ConstantInfo_name c0 = m`
  >- (gvs [] >> metis_tac []) >>
  `m <> CL_ConstantInfo_name c0` by metis_tac [] >>
  gvs [] >> metis_tac []
QED
