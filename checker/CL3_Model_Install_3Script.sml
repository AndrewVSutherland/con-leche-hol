Theory CL3_Model_Install_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Model_Env_Laws CLT_Semantics_Interp CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_Laws_1 CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2
  CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4 CL3_Verify_Denote_EnvExtend_5 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Install_1 CL3_Model_Install_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_pushTable_mono  Model_Install.lean:137 *)
Theorem CL_Model_denote_pushTable_mono:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (t:CL_ProjTable).
    CL_Env_findTableQ env t.structName = NONE ==>
    (!(e:CL_Expr) (psi:CL_Name -> num) (d:num).
       CL_Verify_ConstsBound env e ==>
       (!(ea:CL_Term_Term).
          CL_Verify_denote acval env psi d e = SOME ea ==>
          CL_Verify_denote acval <| consts := env.consts ; tables := (t :: env.tables) |> psi d e = SOME ea))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qspecl_then [`env`, `<| consts := env.consts; tables := t :: env.tables |>`,
               `acval`, `psi`] mp_tac CL_Verify_denote_envExtend_mono >>
  impl_tac >- simp [CL_Verify_FindPreserved_def, CL_Env_findQ_def] >>
  simp [CL_Verify_LitGuardsMono_def, CL_strLitSupported_def,
        CL_natLitSupported_def, CL_Env_findQ_def] >>
  impl_tac
  >- (rpt strip_tac >>
      drule CL_Env_findProjQ_some >> strip_tac >>
      `t.structName <> sn` by metis_tac [optionTheory.NOT_SOME_NONE] >>
      simp [CL_Env_findProjQ_def, CL_Env_findTableQ_pushTable]) >>
  metis_tac []
QED
