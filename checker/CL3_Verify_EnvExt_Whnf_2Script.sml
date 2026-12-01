Theory CL3_Verify_EnvExt_Whnf_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_EnvWF_1
  CLT_Kernel_ExprOps CL_Kernel_CoreDefs_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1
  CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5
  CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3 CL3_Verify_EnvExt_Whnf_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem majorToCtor_rel_bindBool[local]:
  CL_Verify_Rel CL_Verify_TT x2 x1 /\
  (!v:bool. CL_Verify_Rel P (k2 v) (k1 v)) ==>
  CL_Verify_Rel P (CL_Except_bind x2 k2) (CL_Except_bind x1 k1)
Proof
  strip_tac >> irule CL_Verify_Rel_bind >>
  qexists_tac `CL_Verify_TT` >> simp []
QED

Theorem majorToCtor_rel_bindType[local]:
  CL_Verify_KR env r2 r1 /\ CL_Verify_Res env e /\
  (!tm. CL_Verify_Res env tm ==>
        CL_Verify_Rel (CL_Verify_Res env) (k2 tm) (k1 tm)) ==>
  CL_Verify_Rel (CL_Verify_Res env)
    (CL_Except_bind (r2.inferIO d e) (\ti. CL_Except_bind (r2.whnf d ti) k2))
    (CL_Except_bind (r1.inferIO d e) (\ti. CL_Except_bind (r1.whnf d ti) k1))
Proof
  rw [CL_Verify_KR_def] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env` >> simp [] >>
  rpt strip_tac >> irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env` >> simp []
QED

Theorem majorToCtor_rel_checkFab[local]:
  CL_Verify_KR env r2 r1 /\ CL_Verify_Res env major /\
  CL_Verify_Res env tm /\ CL_Verify_Res env fab ==>
  CL_Verify_Rel (CL_Verify_Res env)
    (CL_Except_bind (r2.inferIO d fab) (\tf.
       CL_Except_bind (r2.defeq d tm tf) (\v.
         if v then CL_Except_bind
           (if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_CheckM r2 d fab major
            else CL_Except_ok T)
           (\v'. if v' then CL_Except_ok fab else CL_Except_ok major)
         else CL_Except_ok major)))
    (CL_Except_bind (r1.inferIO d fab) (\tf.
       CL_Except_bind (r1.defeq d tm tf) (\v.
         if v then CL_Except_bind
           (if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_CheckM r1 d fab major
            else CL_Except_ok T)
           (\v'. if v' then CL_Except_ok fab else CL_Except_ok major)
         else CL_Except_ok major)))
Proof
  strip_tac >>
  qpat_x_assum `CL_Verify_KR _ _ _` (fn th => assume_tac th >> mp_tac (REWRITE_RULE [CL_Verify_KR_def] th)) >>
  strip_tac >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env` >> simp [] >>
  rpt strip_tac >> irule majorToCtor_rel_bindBool >> simp [] >>
  gen_tac >> IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
  irule majorToCtor_rel_bindBool >> simp [FORALL_BOOL, CL_Verify_Rel_ok] >>
  Cases_on `CL_CheckMode_verifiedChecks mode` >> simp [CL_Verify_Rel_ok, CL_Verify_TT_def] >>
  metis_tac [CL_Verify_proofIrrel_rel]
QED

Theorem majorToCtor_rel_lookupType[local]:
  CL_Verify_EnvExt env1 env2 /\ CL_Env_findQ env1 n = SOME ci ==>
  CL_Verify_Res env1 (CL_ConstantInfo_toConstantVal ci).type
Proof
  metis_tac [CL_Verify_EnvExt_def, CL_Verify_StoredFacts_type]
QED

Theorem majorToCtor_rel_ctorFormer[local]:
  CL_Verify_EnvExt env1 env2 /\
  CL_Env_findQ env1 n = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT) ==>
  IS_SOME (CL_Env_findQ env1 TT)
Proof
  strip_tac >>
  `CL_EnvWF env1` by metis_tac [CL_Verify_EnvExt_def, CL_Verify_StoredFacts_def] >>
  `CL_Verify_Res env1 cv.type` by
    metis_tac [majorToCtor_rel_lookupType, CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_EnvWF_ctorHead, CL_Verify_res_head, CL_Verify_res_piResult]
QED

Theorem majorToCtor_rel_takeFab[local]:
  IS_SOME (CL_Env_findQ env ctor) /\ CL_Verify_Res env tm ==>
  CL_Verify_Res env
    (CL_Expr_mkAppN (CL_Expr_const ctor us) (TAKE n (CL_Expr_getAppArgs tm)))
Proof
  strip_tac >> irule CL_Verify_res_mkAppN >> simp [CL_Verify_res_const] >>
  metis_tac [CL_Verify_res_take, CL_Verify_res_getAppArgs]
QED

Theorem majorToCtor_rel_etaFab[local]:
  IS_SOME (CL_Env_findQ env ctor) /\ IS_SOME (CL_Env_findQ env TT) /\
  CL_Verify_Res env tm /\ CL_Verify_Res env major ==>
  CL_Verify_Res env
    (CL_Expr_mkAppN (CL_Expr_const ctor us)
      (CL_etaFabArgsE TT (CL_Expr_getAppArgs tm) major nF))
Proof
  strip_tac >> irule CL_Verify_res_mkAppN >>
  simp [CL_Verify_res_const, CL_etaFabArgsE_def, MEM_APPEND] >>
  metis_tac [CL_Verify_res_getAppArgs, CL_Verify_res_etaProjs]
QED

Theorem majorToCtor_rel_andFab[local]:
  IS_SOME (CL_Env_findQ env ctor) /\ IS_SOME (CL_Env_findQ env TT) /\
  CL_Verify_Res env tm /\ CL_Verify_Res env major ==>
  CL_Verify_Res env
    (CL_Expr_mkAppN (CL_Expr_const ctor us)
      (CL_Expr_getAppArgs tm ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
Proof
  strip_tac >> irule CL_Verify_res_mkAppN >>
  simp [CL_Verify_res_const, MEM_APPEND] >>
  metis_tac [CL_Verify_res_getAppArgs, CL_Verify_res_proj]
QED

(* Lean: ConLeche.Verify.majorToCtor_rel  Verify_EnvExt_Whnf.lean:211 *)
Theorem CL_Verify_majorToCtor_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (name:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
          (!(rl:CL_RecRule). MEM rl rules ==> IS_SOME (CL_Env_findQ env1 rl.ctor)) ==>
          CL_Verify_Res env1 major ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_majorToCtor_CheckM mode r2 env2 d name isK rules major)
            (CL_majorToCtor_CheckM mode r1 env1 d name isK rules major)))
Proof
  rpt strip_tac >>
  `CL_isCtorApp env2 major = CL_isCtorApp env1 major` by
    metis_tac [CL_Verify_isCtorApp_ext] >>
  simp [CL_majorToCtor_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
  Cases_on `rules` >> simp [CL_Verify_Rel_ok] >>
  rename1 `!rl. MEM rl (hd::rest) ==> IS_SOME (CL_Env_findQ env1 rl.ctor)` >>
  Cases_on `rest` >> simp [CL_Verify_Rel_ok] >>
  rename1 `!rl. MEM rl [rl0] ==> IS_SOME (CL_Env_findQ env1 rl.ctor)` >>
  `IS_SOME (CL_Env_findQ env1 rl0.ctor)` by metis_tac [MEM] >>
  `CL_Env_findQ env2 rl0.ctor = CL_Env_findQ env1 rl0.ctor` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  Cases_on `CL_Env_findQ env1 rl0.ctor` >> simp [CL_Verify_Rel_ok] >>
  rename1 `CL_Env_findQ env1 rl0.ctor = SOME ci` >>
  Cases_on `ci` >> simp [CL_Verify_Rel_ok] >>
  rename1 `CL_Env_findQ env1 rl0.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` >>
  `IS_SOME (CL_Env_findQ env1 TT)` by metis_tac [majorToCtor_rel_ctorFormer] >>
  `CL_Env_findQ env2 TT = CL_Env_findQ env1 TT` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  Cases_on `CL_Env_findQ env1 TT` >> simp [CL_Verify_Rel_ok] >>
  rename1 `CL_Env_findQ env1 TT = SOME ciT` >>
  Cases_on `ciT` >> simp [CL_Verify_Rel_ok] >>
  rename1 `CL_Env_findQ env1 TT = SOME (CL_ConstantInfo_indInfo cvT caps)` >>
  IF_CASES_TAC >> simp []
  >- (irule majorToCtor_rel_bindType >> simp [] >>
      rpt strip_tac >> rename1 `CL_Expr_getAppFn tm` >> Cases_on `CL_Expr_getAppFn tm` >> simp [CL_Verify_Rel_ok] >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok, LET_THM] >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
      irule majorToCtor_rel_checkFab >> simp [majorToCtor_rel_takeFab]) >>
  `CL_Env_findTableQ env2 TT = CL_Env_findTableQ env1 TT` by
    metis_tac [CL_Verify_EnvExt_def] >>
  `CL_Verify_Res env1 cvT.type` by
    metis_tac [majorToCtor_rel_lookupType, CL_ConstantInfo_toConstantVal_def] >>
  simp [] >>
  Cases_on `CL_etaRescueTableQ (CL_Env_findTableQ env1 TT) rl0.ctor cvj cvT caps` >> simp []
  >- (IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
      `!ctor nP. CL_andRescueSlots env2 ctor nP = CL_andRescueSlots env1 ctor nP` by
        metis_tac [CL_Verify_andRescueSlots_ext] >>
      irule majorToCtor_rel_bindType >> simp [] >>
      rpt strip_tac >> rename1 `CL_Expr_getAppFn tm` >> Cases_on `CL_Expr_getAppFn tm` >> simp [CL_Verify_Rel_ok] >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok, LET_THM] >>
      IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
      irule majorToCtor_rel_checkFab >> simp [] >>
      irule majorToCtor_rel_andFab >> gvs []) >>
  rename1 `CL_etaRescueTableQ _ rl0.ctor cvj cvT caps = SOME tbl` >>
  `tbl.ctor = rl0.ctor` by metis_tac [CL_etaRescueTableQ_inv] >>
  irule majorToCtor_rel_bindType >> simp [] >>
  rpt strip_tac >> rename1 `CL_Expr_getAppFn tm` >> Cases_on `CL_Expr_getAppFn tm` >> simp [CL_Verify_Rel_ok] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
  irule majorToCtor_rel_bindBool >> conj_tac
  >~ [`CL_Verify_Rel CL_Verify_TT _ _`]
  >- metis_tac [CL_Verify_familyNeverZeroAt_rel] >>
  simp [FORALL_BOOL, CL_Verify_Rel_ok, LET_THM] >>
  IF_CASES_TAC >> simp [CL_Verify_Rel_ok] >>
  irule CL_Verify_Rel_ok >> irule majorToCtor_rel_etaFab >> gvs []
QED
