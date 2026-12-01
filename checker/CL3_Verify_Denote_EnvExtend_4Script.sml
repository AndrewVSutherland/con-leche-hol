Theory CL3_Verify_Denote_EnvExtend_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Basis_Names CL_Verify_Denote_Lemmas_1 CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Verify_Level CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_envExtend_mono  Verify_Denote_EnvExtend.lean:166 *)
Theorem CL_Verify_denote_envExtend_mono:
  !(env0:CL_Env) (env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num).
    CL_Verify_FindPreserved env0 env ==>
    CL_Verify_LitGuardsMono env0 env ==>
    (!(sn:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env0 sn i = SOME entry ==> CL_Env_findProjQ env sn i = SOME entry) ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_ConstsBound env0 e ==>
       (!(ea:CL_Term_Term).
          CL_Verify_denote acval env0 phi d e = SOME ea ==> CL_Verify_denote acval env phi d e = SOME ea))
Proof
  qsuff_tac `!acval env0 phi d e env.
     CL_Verify_FindPreserved env0 env ==>
     CL_Verify_LitGuardsMono env0 env ==>
     (!sn i entry. CL_Env_findProjQ env0 sn i = SOME entry ==>
                   CL_Env_findProjQ env sn i = SOME entry) ==>
     CL_Verify_ConstsBound env0 e ==>
     !ea. CL_Verify_denote acval env0 phi d e = SOME ea ==>
          CL_Verify_denote acval env phi d e = SOME ea`
  >- (rpt strip_tac >> first_x_assum (qspecl_then [`acval`, `env0`, `phi`, `d`, `e`, `env`] mp_tac) >> simp []) >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac
  >| [fs [CL_Verify_denote_def],
      fs [CL_Verify_denote_def],
      fs [CL_Verify_constsBound_const] >>
        Cases_on `CL_Env_findQ env0 n` >>
        fs [CL_Verify_FindPreserved_def, CL_Verify_denote_def] >>
        res_tac >> fs [],
      rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_forallE ty body) = SOME _` >>
        fs [CL_Verify_constsBound_forallE] >>
        drule CL_Verify_denote_forallE_inv >> strip_tac >>
        `CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)`
          by metis_tac [CL_Verify_ConstsBound_instantiate1, CL_Verify_constsBound_fvar] >>
        `CL_Verify_denote acval env phi d ty = SOME ta` by metis_tac [] >>
        `CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = SOME ba`
          by metis_tac [] >> simp [CL_Verify_denote_def],
      rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lam ty body) = SOME _` >>
        fs [CL_Verify_constsBound_lam] >>
        drule CL_Verify_denote_lam_inv >> strip_tac >>
        `CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)`
          by metis_tac [CL_Verify_ConstsBound_instantiate1, CL_Verify_constsBound_fvar] >>
        `CL_Verify_denote acval env phi d ty = SOME ta` by metis_tac [] >>
        `CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = SOME ba`
          by metis_tac [] >> simp [CL_Verify_denote_def],
      rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_app f a) = SOME _` >>
        fs [CL_Verify_constsBound_app] >>
        drule CL_Verify_denote_app_inv >> strip_tac >>
        `CL_Verify_denote acval env phi d f = SOME fa` by metis_tac [] >>
        `CL_Verify_denote acval env phi d a = SOME aa` by metis_tac [] >>
        simp [CL_Verify_denote_def],
      rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_letE ty v b) = SOME _` >>
        fs [CL_Verify_constsBound_letE] >>
        drule CL_Verify_denote_letE_inv >> strip_tac >>
        `CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)`
          by metis_tac [CL_Verify_ConstsBound_instantiate1, CL_Verify_constsBound_fvar] >>
        `CL_Verify_denote acval env phi d ty = SOME ta` by metis_tac [] >>
        `CL_Verify_denote acval env phi d v = SOME va` by metis_tac [] >>
        `CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) = SOME ba`
          by metis_tac [] >> simp [CL_Verify_denote_def],
      rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_proj sn i e) = SOME _` >>
        fs [CL_Verify_constsBound_proj] >>
        drule CL_Verify_denote_proj_inv >> strip_tac >>
        `CL_Verify_denote acval env phi d e = SOME ia` by metis_tac [] >>
        `CL_Env_findProjQ env sn i = SOME entry` by metis_tac [] >>
        simp [CL_Verify_denote_def],
      Cases_on `CL_natLitSupported env0` >>
        fs [CL_Verify_denote_def, CL_Verify_LitGuardsMono_def],
      Cases_on `CL_strLitSupported env0` >>
        fs [CL_Verify_denote_def, CL_Verify_LitGuardsMono_def] >>
        drule CL_Verify_strLitSupported_listNames >> strip_tac >>
        `CL_Verify_levelParamsAt env0 CL_listNilName = CL_Verify_levelParamsAt env CL_listNilName /\
         CL_Verify_levelParamsAt env0 CL_listConsName = CL_Verify_levelParamsAt env CL_listConsName`
          by metis_tac [CL_Verify_levelParamsAt_congr] >> fs [],
      fs [CL_Verify_denote_def]]
QED
