Theory CL3_Model_Install_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Model_Env_Laws CLT_Semantics_Interp CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ModelExt  Model_Install.lean:91 *)
Definition CL_Model_ModelExt_def:
  CL_Model_ModelExt (L:'V CL_SetTheory_ops) (env:CL_Env) mp (env':CL_Env)
    (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> CL_Env_findQ env' n = CL_Env_findQ env n) /\
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> acval' n = mp n) /\
    (!(psi:CL_Name -> num) (d:num) (e:CL_Expr) (ea:CL_Term_Term).
       CL_Verify_ConstsBound env e ==>
       CL_Verify_denote mp env psi d e = SOME ea ==>
       CL_Verify_denote acval' env' psi d e = SOME ea)
End

(* Lean: ConLeche.Model.ModelExt.find  Model_Install.lean:105 *)
Theorem CL_Model_ModelExt_find:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_ModelExt L env (FST mp) env' acval' ==>
          (!(n:CL_Name) (ci:CL_ConstantInfo).
             CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci)))
Proof
  simp [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_EXISTS]
QED

(* Lean: ConLeche.Model.ModelExt.back  Model_Install.lean:109 *)
Theorem CL_Model_ModelExt_back:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_ModelExt L env (FST mp) env' acval' ==>
          (!(n:CL_Name) (ci:CL_ConstantInfo).
             IS_SOME (CL_Env_findQ env n) ==> CL_Env_findQ env' n = SOME ci ==> CL_Env_findQ env n = SOME ci)))
Proof
  simp [CL_Model_ModelExt_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.ModelExt.leafOf  Model_Install.lean:114 *)
Theorem CL_Model_ModelExt_leafOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_ModelExt L env (FST mp) env' acval' ==>
          (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env n = SOME ci ==> acval' n = FST mp n)))
Proof
  simp [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_EXISTS]
QED

(* Lean: ConLeche.Model.ModelExt.cons  Model_Install.lean:118 *)
Theorem CL_Model_ModelExt_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(A:(CL_Name -> num) -> CL_Term_Term).
             CL_Model_ModelExt L env (FST mp) <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A))))
Proof
  rw [CL_Model_ModelExt_def]
  >- (irule CL_Env_findQ_cons_of_isSome >> simp [])
  >- (irule CL_Verify_acvalWith_ne >> CCONTR_TAC >> gvs [])
  >> metis_tac [CL_Model_denote_cons_mono]
QED

(* Lean: ConLeche.Model.ModelExt.consOf  Model_Install.lean:126 *)
Theorem CL_Model_ModelExt_consOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             CL_Model_ModelExt L env (FST mp) <| consts := (c0 :: env.consts) ; tables := env.tables |> m2)))
Proof
  rpt strip_tac >> gvs [] >> metis_tac [CL_Model_ModelExt_cons]
QED
