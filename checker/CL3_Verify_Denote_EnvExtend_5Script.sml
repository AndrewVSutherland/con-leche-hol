Theory CL3_Verify_Denote_EnvExtend_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Basis_Names CL_Verify_Denote_Lemmas_1 CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Verify_Level CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3
  CL3_Verify_Denote_EnvExtend_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_envExtend_mono_ok  Verify_Denote_EnvExtend.lean:273 *)
Theorem CL_Verify_denote_envExtend_mono_ok:
  !(env0:CL_Env) (env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num).
    CL_Verify_FindPreserved env0 env ==>
    CL_Verify_LitGuardsMono env0 env ==>
    (!(sn:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env0 sn i = SOME entry ==> CL_Env_findProjQ env sn i = SOME entry) ==>
    (!(d:num) (e:CL_Expr) (ea:CL_Term_Term).
       CL_Verify_denote acval env0 phi d e = SOME ea ==> CL_Verify_denote acval env phi d e = SOME ea)
Proof
  qsuff_tac `!acval env0 phi d e env.
    CL_Verify_FindPreserved env0 env ==>
    CL_Verify_LitGuardsMono env0 env ==>
    (!sn i entry. CL_Env_findProjQ env0 sn i = SOME entry ==>
                  CL_Env_findProjQ env sn i = SOME entry) ==>
    !ea. CL_Verify_denote acval env0 phi d e = SOME ea ==>
         CL_Verify_denote acval env phi d e = SOME ea`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs [CL_Verify_denote_def, AllCaseEqs ()] >>
  gvs [CL_Verify_LitGuardsMono_def]
  >~ [`CL_Env_findQ env n`] >-
    (qexists_tac `ci` >> fs [CL_Verify_FindPreserved_def])
  >~ [`CL_Env_findProjQ env sn i`] >-
    (qexists_tac `v` >> simp []) >>
  drule CL_Verify_strLitSupported_listNames >> strip_tac >>
  drule_then assume_tac CL_Verify_levelParamsAt_congr >> simp []
QED
