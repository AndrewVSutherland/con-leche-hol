Theory CL3_Model_Inductives_StructFrameKit_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_Kernel_Expr CLT_Semantics_Tower_TowerKit CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FormerData.cross  Model_Inductives_StructFrameKit.lean:1415 *)
Theorem CL_Model_FormerData_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvT:CL_ConstantVal) (nP:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cvT nP resSort pps ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             CL_Verify_ConstsBound env cvT.type ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                CL_Model_FormerData L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 cvT nP
                  resSort
                  pps))))
Proof
  rpt strip_tac >>
  gvs [CL_Model_FormerData_def] >>
  rpt strip_tac >>
  irule CL_Model_denote_cons_mono >>
  asm_simp_tac (srw_ss()) []
QED

(* Lean: ConLeche.Model.FormerData.pushTable  Model_Inductives_StructFrameKit.lean:1437 *)
Theorem CL_Model_FormerData_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvT:CL_ConstantVal) (nP:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cvT nP resSort pps ==>
          (!(t:CL_ProjTable).
             CL_Env_findTableQ env t.structName = NONE ==>
             CL_Verify_ConstsBound env cvT.type ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> m2 ==>
                m2 = m ==>
                CL_Model_FormerData L <| consts := env.consts ; tables := (t :: env.tables) |> m2 cvT nP
                  resSort
                  pps))))
Proof
  rpt strip_tac >>
  gvs [CL_Model_FormerData_def] >>
  rpt strip_tac >>
  irule CL_Model_denote_pushTable_mono >>
  asm_simp_tac (srw_ss()) []
QED
