Theory CL3_Verify_Denote_EnvExtend_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Verify_Level
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_EnvExtend_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_envExtend  Verify_Denote_EnvExtend.lean:51 *)
Theorem CL_Verify_denote_envExtend:
  !(env0:CL_Env) (env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num).
    CL_Verify_FindPreserved env0 env ==>
    CL_Verify_LitGuardsAgree env0 env ==>
    (!(sn:CL_Name) (i:num). CL_Env_findProjQ env sn i = CL_Env_findProjQ env0 sn i) ==>
    CL_Verify_DenotePEnvExtend env0 env acval phi
Proof
  let
    fun use_ih expr depth =
      qpat_assum ‘!e'. CL_Expr_sizeB e' < _ ==> _’
        (qspec_then expr mp_tac) >>
      impl_tac >- (simp [CL_Expr_sizeB_def, CLT_sizeB_instantiate1] >>
                   intLib.ARITH_TAC) >>
      disch_then (qspec_then depth mp_tac) >>
      impl_tac >- (simp [CL_Verify_constsBound_fvar] >>
                   metis_tac [CL_Verify_ConstsBound_instantiate1,
                              CL_Verify_constsBound_fvar]) >>
      disch_tac
    val binder =
      use_ih ‘ty’ ‘d’ >>
      use_ih ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ ‘d + 1’ >>
      asm_simp_tac bool_ss [CL_Verify_denote_def]
  in
    PURE_REWRITE_TAC [CL_Verify_DenotePEnvExtend_def] >>
    rpt gen_tac >> rpt disch_tac >> rpt gen_tac >>
    qid_spec_tac ‘d’ >> qid_spec_tac ‘e’ >>
    numLib.measureInduct_on ‘CL_Expr_sizeB e’ >> Cases_on ‘e’ >>
    simp [CL_Verify_constsBound_const, CL_Verify_constsBound_forallE,
          CL_Verify_constsBound_lam, CL_Verify_constsBound_app,
          CL_Verify_constsBound_letE, CL_Verify_constsBound_proj] >>
    rpt strip_tac
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_const n us)’] >-
      (Cases_on ‘CL_Env_findQ env0 n’ >> fs [] >>
       ‘CL_Env_findQ env n = SOME x’ by metis_tac [CL_Verify_FindPreserved_def] >>
       simp [CL_Verify_denote_def])
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_forallE ty body)’] >- binder
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_lam ty body)’] >- binder
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_app f a)’] >-
      (use_ih ‘f’ ‘d’ >> use_ih ‘a’ ‘d’ >>
       asm_simp_tac bool_ss [CL_Verify_denote_def])
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_letE ty vall body)’] >-
      (use_ih ‘ty’ ‘d’ >> use_ih ‘vall’ ‘d’ >>
       use_ih ‘CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0’ ‘d + 1’ >>
       asm_simp_tac bool_ss [CL_Verify_denote_def])
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_proj sn i sub)’] >-
      (use_ih ‘sub’ ‘d’ >> asm_simp_tac bool_ss [CL_Verify_denote_def])
    >~ [‘CL_Verify_denote _ _ _ d (CL_Expr_lit l)’] >-
      (fs [CL_Verify_LitGuardsAgree_def] >> Cases_on ‘l’ >>
       asm_simp_tac bool_ss [CL_Verify_denote_def] >>
       IF_CASES_TAC >> simp [] >>
       ‘CL_strLitSupported env0’ by metis_tac [] >>
       drule CL_Verify_strLitSupported_listNames >> strip_tac >>
       drule CL_Verify_levelParamsAt_congr >> strip_tac >>
       simp [])
    >> simp [CL_Verify_denote_def]
  end
QED
