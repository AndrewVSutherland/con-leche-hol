Theory CL3_Model_Install_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Model_Env_Laws CLT_Semantics_Interp CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Verify_Denote_EnvExtend_1
  CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4
  CL3_Verify_Denote_EnvExtend_5 CL3_Verify_Denote_AcvalCongr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.findPreserved_cons  Model_Install.lean:46 *)
Theorem CL_Model_findPreserved_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    CL_Verify_FindPreserved env <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rw [CL_Verify_FindPreserved_def] >>
  Cases_on ‘CL_ConstantInfo_name c0 = n’ >>
  gvs [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.denote_cons_mono  Model_Install.lean:61 *)
Theorem CL_Model_denote_cons_mono:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    (!(e:CL_Expr) (psi:CL_Name -> num) (d:num).
       CL_Verify_ConstsBound env e ==>
       (!(ea:CL_Term_Term).
          CL_Verify_denote acval env psi d e = SOME ea ==>
          CL_Verify_denote (CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A)
            <| consts := (c0 :: env.consts) ; tables := env.tables |>
            psi
            d
            e =
            SOME ea))
Proof
  rpt strip_tac >>
  ‘CL_Verify_FindPreserved env <| consts := c0 :: env.consts; tables := env.tables |>’
    by (irule CL_Model_findPreserved_cons >> first_assum ACCEPT_TAC) >>
  ‘CL_Verify_LitGuardsMono env <| consts := c0 :: env.consts; tables := env.tables |>’
    by (irule CL_Verify_litGuardsMono_cons >> first_assum ACCEPT_TAC) >>
  ‘!sn i entry. CL_Env_findProjQ env sn i = SOME entry ==>
       CL_Env_findProjQ <| consts := c0 :: env.consts; tables := env.tables |> sn i = SOME entry’
    by (qspecl_then [‘env’, ‘<| consts := c0 :: env.consts; tables := env.tables |>’]
          mp_tac CL_Verify_findProjQ_mono_of_tables >> simp [])  >>
  qspecl_then [‘env’, ‘<| consts := c0 :: env.consts; tables := env.tables |>’,
               ‘CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A’, ‘psi’]
    mp_tac CL_Verify_denote_envExtend_mono >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘d’, ‘e’] mp_tac) >>
  simp [CL_Verify_denote_acvalWith_fresh]
QED
