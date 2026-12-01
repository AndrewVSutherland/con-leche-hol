Theory CL3_Model_BasisRename_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT_Kernel_Expr CLT_Verify_Level CLT_Term_Syntax CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Verify_Level_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.renTr  Model_BasisRename.lean:29 *)
Definition CL_Model_renTr_def:
  (CL_Model_renTr : CL_Env -> CL_Env -> CL_Name -> (CL_Name -> num) -> CL_Name -> num) (env:CL_Env)
    (env':CL_Env)
    (n:CL_Name)
    (psi:CL_Name -> num) =
    case (CL_Env_findQ env n, CL_Env_findQ env' n) of
      (SOME (c:CL_ConstantInfo), SOME (c':CL_ConstantInfo)) =>
          CL_Level_substFn psi (CL_ConstantInfo_toConstantVal c).levelParams
            (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams)
    | (_, _) => psi
End

(* Lean: ConLeche.Model.renAcval  Model_BasisRename.lean:36 *)
Definition CL_Model_renAcval_def:
  (CL_Model_renAcval : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_Env -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (env':CL_Env)
    (n:CL_Name)
    (psi:CL_Name -> num) =
    acval n (CL_Model_renTr env env' n psi)
End

(* Lean: ConLeche.Model.renAcval_inst  Model_BasisRename.lean:48 *)
Theorem CL_Model_renAcval_inst:
  !(env:CL_Env) (env':CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
          acval n psi1 = acval n psi2)) ==>
    (!(n:CL_Name) (c:CL_ConstantInfo) (c':CL_ConstantInfo).
       CL_Env_findQ env n = SOME c ==>
       CL_Env_findQ env' n = SOME c' ==>
       CL_Verify_LpsCopy c c' ==>
       (!(phi:CL_Name -> num) (us:CL_Level list).
          LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams ==>
          CL_Model_renAcval acval env env' n
            (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal c').levelParams us) =
            acval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal c).levelParams us)))
Proof
  PURE_REWRITE_TAC [CL_Verify_LpsCopy_def] >> rpt strip_tac >>
  gvs [CL_Model_renAcval_def, CL_Model_renTr_def, CL_Level_substFn_param_self] >>
  first_x_assum (qspecl_then [`n`, `c`] (drule_then irule)) >>
  qspecl_then
    [`(CL_ConstantInfo_toConstantVal c).levelParams`,
     `(CL_ConstantInfo_toConstantVal c').levelParams`, `us`, `phi`,
     `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal c').levelParams us`]
    mp_tac CL_Verify_substFn_ren >>
  rpt (impl_tac >- (fs [] >> metis_tac [])) >> simp []
QED

(* Lean: ConLeche.Model.renAcval_same  Model_BasisRename.lean:66 *)
Theorem CL_Model_renAcval_same:
  !(env:CL_Env) (env':CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name).
    CL_Env_findQ env' n = CL_Env_findQ env n ==> CL_Model_renAcval acval env env' n = acval n
Proof
  rpt strip_tac >> simp [FUN_EQ_THM, CL_Model_renAcval_def, CL_Model_renTr_def] >>
  Cases_on `CL_Env_findQ env n` >> simp [CL_Level_substFn_param_self]
QED
