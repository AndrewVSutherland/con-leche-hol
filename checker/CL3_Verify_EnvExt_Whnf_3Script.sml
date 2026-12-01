Theory CL3_Verify_EnvExt_Whnf_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_EnvWF_1
  CLT_Verify_Inductives_NestedRead CLT_Verify_EnvPreds CLT_Kernel_ExprOps CLT_Kernel_PropRead CLT_Verify_EnvWF CLT3_Kernel_CoreDefs
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2
  CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1
  CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3 CL3_Verify_IotaReduct_1 CL3_Verify_EnvExt_Whnf_1
  CL3_Verify_EnvExt_Whnf_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun FIRST_SOLVE ts = FIRST (map (fn t => t >> NO_TAC) ts);
val ok_rel = CL_Verify_Rel_ok;
fun bind_rel q = irule CL_Verify_Rel_bind >> qexists_tac q >> BETA_TAC;
val ite_rel = irule CL_Verify_Rel_ite >> conj_tac >> disch_tac;

(* Lean: ConLeche.Verify.litMajorToCtor_rel  Verify_EnvExt_Whnf.lean:317 *)
Theorem CL_Verify_litMajorToCtor_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_litMajorToCtor_CheckM r2 env2 d e)
            (CL_litMajorToCtor_CheckM r1 env1 d e)))
Proof
  rpt strip_tac >> Cases_on `e` >> simp [CL_litMajorToCtor_CheckM_def] >>
  TRY (FIRST_SOLVE [fs [CL_Verify_Rel_def, CL_Verify_litToCtorIfNat_ext, CL_Verify_res_litToCtorIfNat]]) >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >> simp [CL_litMajorToCtor_CheckM_def] >>
  TRY (FIRST_SOLVE [fs [CL_Verify_Rel_def, CL_Verify_litToCtorIfNat_ext, CL_Verify_res_litToCtorIfNat]]) >>
  `CL_strLitStored env2 = CL_strLitStored env1`
    by metis_tac [CL_Verify_strLit_of_res] >> simp [] >>
  ite_rel >> simp [CL_Verify_Rel_ok] >>
  metis_tac [CL_Verify_KR_def, CL_Verify_res_strLitToConstructor, ok_rel]
QED

(* Lean: ConLeche.Verify.projLitToCtor_rel  Verify_EnvExt_Whnf.lean:335 *)
Theorem CL_Verify_projLitToCtor_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_projLitToCtor_CheckM r2 env2 d e)
            (CL_projLitToCtor_CheckM r1 env1 d e)))
Proof
  rpt strip_tac >> Cases_on `e` >> simp [CL_projLitToCtor_CheckM_def] >>
  TRY (FIRST_SOLVE [fs [CL_Verify_Rel_def]]) >>
  rename1 `CL_Expr_lit l` >> Cases_on `l` >> simp [CL_projLitToCtor_CheckM_def] >>
  TRY (FIRST_SOLVE [fs [CL_Verify_Rel_def]]) >>
  `CL_strLitStored env2 = CL_strLitStored env1`
    by metis_tac [CL_Verify_strLit_of_res] >> simp [] >>
  ite_rel >> simp [CL_Verify_Rel_ok] >>
  metis_tac [CL_Verify_KR_def, CL_Verify_res_strLitToConstructor, ok_rel]
QED

(* Lean: ConLeche.Verify.prepareTail_rel  Verify_EnvExt_Whnf.lean:353 *)
Theorem CL_Verify_prepareTail_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (name:CL_Name) (isK:bool) (rules:CL_RecRule list) (mE:CL_Expr).
          (!(rl:CL_RecRule). MEM rl rules ==> IS_SOME (CL_Env_findQ env1 rl.ctor)) ==>
          CL_Verify_Res env1 mE ==>
          CL_Verify_Rel (CL_Verify_Res env1)
            (if CL_isCtorApp env2 mE /\ ~CL_Expr_isNatSuccApp mE then
               CL_Except_ok mE
             else
               CL_Except_bind (r2.whnf d mE) (\(major0:CL_Expr).
               CL_Except_bind (CL_litMajorToCtor_CheckM r2 env2 d major0) (\(major1:CL_Expr).
               CL_majorToCtor_CheckM mode r2 env2 d name isK rules major1)))
            (if CL_isCtorApp env1 mE /\ ~CL_Expr_isNatSuccApp mE then
               CL_Except_ok mE
             else
               CL_Except_bind (r1.whnf d mE) (\(major0:CL_Expr).
               CL_Except_bind (CL_litMajorToCtor_CheckM r1 env1 d major0) (\(major1:CL_Expr).
               CL_majorToCtor_CheckM mode r1 env1 d name isK rules major1)))))
Proof
  rpt strip_tac >>
  `CL_isCtorApp env2 mE = CL_isCtorApp env1 mE` by metis_tac [CL_Verify_isCtorApp_ext] >>
  simp [] >>
  ite_rel >- (irule ok_rel >> first_assum ACCEPT_TAC) >>
  bind_rel `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >> bind_rel `CL_Verify_Res env1` >> conj_tac
      >- (rpt strip_tac >> metis_tac [CL_Verify_majorToCtor_rel]) >>
      metis_tac [CL_Verify_litMajorToCtor_rel]) >>
  fs [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.prepareMajor_rel  Verify_EnvExt_Whnf.lean:371 *)
Theorem CL_Verify_prepareMajor_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (name:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
          (!(rl:CL_RecRule). MEM rl rules ==> IS_SOME (CL_Env_findQ env1 rl.ctor)) ==>
          CL_Verify_Res env1 major ==>
          CL_Verify_Rel (CL_Verify_Res env1) (CL_prepareMajor_CheckM mode r2 env2 d name isK rules major)
            (CL_prepareMajor_CheckM mode r1 env1 d name isK rules major)))
Proof
  rpt strip_tac >> simp [CL_prepareMajor_CheckM_def, CL_Except_bind_simps] >>
  ite_rel
  >- (bind_rel `CL_Verify_Res env1` >> conj_tac
      >- (rpt strip_tac >> rename1 `CL_isCtorApp _ mk` >>
          `CL_isCtorApp env2 mk = CL_isCtorApp env1 mk` by metis_tac [CL_Verify_isCtorApp_ext] >>
          simp [] >>
          ite_rel >> metis_tac [CL_Verify_litMajorToCtor_rel, ok_rel]) >>
      metis_tac [CL_Verify_majorToCtor_rel]) >>
  ite_rel >- metis_tac [CL_Verify_prepareTail_rel] >>
  bind_rel `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >> metis_tac [CL_Verify_prepareTail_rel]) >>
  metis_tac [CL_Verify_majorToCtor_rel]
QED

val none_rel = simp [CL_Verify_Rel_ok, CL_Verify_resO_none];
val whnf_rel = fs [CL_Verify_KR_def];

(* Lean: ConLeche.Verify.reduceNat_rel  Verify_EnvExt_Whnf.lean:386 *)
Theorem CL_Verify_reduceNat_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_ResO env1) (CL_reduceNat_CheckM r2 env2 d e)
            (CL_reduceNat_CheckM r1 env1 d e)))
Proof
  rpt strip_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  Cases_on `e` >> simp [CL_reduceNat_CheckM_def] >> none_rel >>
  rename1 `CL_Expr_app f a` >>
  fs [CL_Verify_res_app] >>
  Cases_on `f` >> simp [CL_reduceNat_CheckM_def] >> none_rel
  >~ [`CL_Expr_app (CL_Expr_const c us) a`]
  >- (Cases_on `us` >> simp [CL_reduceNat_CheckM_def] >> none_rel >>
      fs [CL_Verify_res_const] >> Cases_on `c = CL_natSuccName` >> gvs [] >> none_rel >>
      `CL_natLitStored env2 = CL_natLitStored env1`
        by (irule CL_Verify_natLit_ext >> fs []) >> simp [] >>
      ite_rel >> none_rel >>
      bind_rel `CL_Verify_Res env1` >> conj_tac >> TRY (FIRST_SOLVE [whnf_rel]) >>
      rpt strip_tac >> rename1 `CL_rawNatLitQ w` >> Cases_on `CL_rawNatLitQ w` >> none_rel >>
      irule ok_rel >> simp [CL_Verify_ResO_def] >> irule CL_Verify_res_natLit >> fs []) >>
  rename1 `CL_Expr_app (CL_Expr_app f b) a` >>
  fs [CL_Verify_res_app] >> Cases_on `f` >> simp [CL_reduceNat_CheckM_def] >> none_rel >>
  rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_CheckM_def] >> none_rel >>
  fs [CL_Verify_res_const] >> ite_rel >> none_rel >>
  bind_rel `CL_Verify_Res env1` >> conj_tac >> TRY (FIRST_SOLVE [whnf_rel]) >>
  rpt strip_tac >> rename1 `CL_rawNatLitQ w` >> Cases_on `CL_rawNatLitQ w` >> none_rel >>
  bind_rel `CL_Verify_Res env1` >> conj_tac >> TRY (FIRST_SOLVE [whnf_rel]) >>
  rpt strip_tac >> rename1 `CL_rawNatLitQ z` >> Cases_on `CL_rawNatLitQ z` >> none_rel >>
  irule ok_rel >> simp [CL_Verify_ResO_def] >>
  rpt strip_tac >>
  drule_all CL_Verify_nat_of_rawNatLit >> disch_tac >>
  drule_all CL_Verify_res_natOpResult >> simp []
QED

Theorem whnf_find_mem[local]:
  !l p x. FIND p l = SOME x ==> MEM x l
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Theorem whnf_rec_pins_res[local]:
  !env c cv mI rP isK rules rl.
    CL_Verify_StoredFacts env /\
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
    MEM rl rules ==>
    !lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
      !p. MEM p pins ==> CL_Verify_Res env p
Proof
  rpt strip_tac >> drule_then assume_tac CL_Env_findQ_mem >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)`
    by (fs [CL_Verify_StoredFacts_def, CL_EnvWF_def]) >>
  fs [CL_ConstWF_def] >>
  `CL_NestedRead (CL_Expr_constsResolve env) cv.levelParams cv.type mI rP
      (LENGTH pins) lvls pins` by metis_tac [] >>
  fs [CL_NestedRead_def, CL_Verify_Res_def]
QED

Theorem whnf_ctor_induct_stored[local]:
  !env cj cvj cnP cnF induct.
    CL_Verify_StoredFacts env /\
    CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF induct) ==>
    IS_SOME (CL_Env_findQ env induct)
Proof
  rpt strip_tac >>
  `CL_EnvWF env` by fs [CL_Verify_StoredFacts_def] >>
  drule_all CL_EnvWF_ctorHead >> strip_tac >>
  drule_all CL_Verify_StoredFacts_type >>
  simp [CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_Verify_res_piResult, CL_Verify_res_head]
QED

val head_lookup = metis_tac [CL_Verify_EnvExt_find_of_isSome, CL_Verify_res_head];
val tt_rel = simp [ok_rel, CL_Verify_TT_def];
val bind_tt = bind_rel `CL_Verify_TT` >> conj_tac;

(* Lean: ConLeche.Verify.iotaRec_rel  Verify_EnvExt_Whnf.lean:438 *)
Theorem CL_Verify_iotaRec_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (e:CL_Expr).
          CL_Verify_Res env1 e ==>
          CL_Verify_Rel (CL_Verify_ResO env1) (CL_iotaRec_CheckM mode r2 env2 d e)
            (CL_iotaRec_CheckM mode r1 env1 d e)))
Proof
  rpt strip_tac >>
  `CL_Verify_StoredFacts env1` by fs [CL_Verify_EnvExt_def] >>
  simp [CL_iotaRec_CheckM_def] >> Cases_on `CL_Expr_getAppFn e` >> none_rel >>
  rename1 `CL_Expr_getAppFn e = CL_Expr_const c us` >>
  `CL_Env_findQ env2 c = CL_Env_findQ env1 c` by head_lookup >> simp [] >>
  Cases_on `CL_Env_findQ env1 c` >> none_rel >>
  rename1 `CL_Env_findQ env1 c = SOME ci` >> Cases_on `ci` >> simp [] >> none_rel >>
  rename1 `CL_Env_findQ env1 c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` >>
  `!rl. MEM rl rules ==> IS_SOME (CL_Env_findQ env1 rl.ctor)`
    by (fs [CL_Verify_StoredFacts_def, CL_RecCtorsStored_def] >> metis_tac [IS_SOME_EXISTS]) >>
  `!a. MEM a (CL_Expr_getAppArgs e) ==> CL_Verify_Res env1 a`
    by metis_tac [CL_Verify_res_getAppArgs] >>
  ite_rel >> none_rel >> bind_rel `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >> rename1 `CL_Expr_getAppFn major` >>
      Cases_on `CL_Expr_getAppFn major` >> none_rel >>
      rename1 `CL_Expr_getAppFn major = CL_Expr_const cj usj` >>
      `CL_Env_findQ env2 cj = CL_Env_findQ env1 cj` by head_lookup >> simp [] >>
      Cases_on `CL_Env_findQ env1 cj` >> none_rel >>
      rename1 `CL_Env_findQ env1 cj = SOME cj'` >> Cases_on `cj'` >> simp [] >> none_rel >>
      rename1 `CL_Env_findQ env1 cj = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF induct)` >>
      Cases_on `FIND (\r:CL_RecRule. r.ctor = cj) rules` >> none_rel >>
      rename1 `FIND _ rules = SOME rl` >>
      `MEM rl rules` by metis_tac [whnf_find_mem] >>
      `!a. MEM a (CL_Expr_getAppArgs major) ==> CL_Verify_Res env1 a`
        by metis_tac [CL_Verify_res_getAppArgs] >>
      ite_rel >> none_rel >>
      `CL_Verify_Res env1 (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)`
        by (irule CL_Verify_res_inst >>
            drule_all CL_Verify_StoredFacts_type >> simp [CL_ConstantInfo_toConstantVal_def]) >>
      `IS_SOME (CL_Env_findQ env1 induct)` by metis_tac [whnf_ctor_induct_stored] >>
      `!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
         !p. MEM p pins ==> CL_Verify_Res env1 p` by metis_tac [whnf_rec_pins_res] >>
      `CL_Verify_Res env1 (CL_RecRule_iotaReduct rl cv.levelParams us rP
         (TAKE rP (CL_Expr_getAppArgs e) ++ DROP cnP (CL_Expr_getAppArgs major)))`
        by (simp [CL_RecRule_iotaReduct_eq_instSpine] >> irule CL_Verify_res_instSpine >>
            conj_tac
            >- (simp [MEM_APPEND] >> metis_tac [CL_Verify_res_take, CL_Verify_res_drop]) >>
            irule CL_Verify_res_inst >> simp [CL_Verify_Res_def] >>
            irule CL_Expr_constsResolve_lamBody >>
            fs [GSYM CL_Verify_Res_def] >> metis_tac [CL_Verify_StoredFacts_rhs]) >>
      bind_tt
      >- (rpt strip_tac >> ite_rel >> none_rel >> simp [ok_rel, CL_Verify_ResO_def]) >>
      ite_rel >> tt_rel >> bind_tt
      >- (rpt strip_tac >> ite_rel >> tt_rel >> bind_tt
          >- (rpt strip_tac >> ite_rel >> tt_rel >> bind_tt
              >- (rpt strip_tac >> ite_rel >> tt_rel >> bind_tt
                  >- (rpt strip_tac >> ite_rel >> tt_rel >>
                      irule CL_Verify_iotaIndexOk_rel >>
                      simp [] >> metis_tac [CL_Verify_res_take, CL_Verify_res_drop]) >>
                  irule CL_Verify_iotaCertsFull_rel >> simp []) >>
              irule CL_Verify_defEqList_rel >> simp [] >>
              metis_tac [CL_Verify_res_take, CL_Verify_res_recFireComparands]) >>
          irule CL_Verify_Rel_triv) >>
      irule CL_Verify_iotaCaseAt_rel >> simp []) >>
  irule CL_Verify_prepareMajor_rel >> simp [] >>
  irule CL_Verify_res_getD >> simp [CL_Verify_res_bvar]
QED

(* Lean: ConLeche.Verify.reduceProjCore_rel  Verify_EnvExt_Whnf.lean:511 *)
Theorem CL_Verify_reduceProjCore_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(mode:CL_CheckMode) (sn:CL_Name) (i:num) (c:CL_Expr).
          IS_SOME (CL_Env_findQ env1 sn) ==>
          CL_Verify_Res env1 c ==>
          CL_Verify_Rel (CL_Verify_ResO env1) (CL_reduceProjCore_CheckM mode r2 env2 d sn i c)
            (CL_reduceProjCore_CheckM mode r1 env1 d sn i c)))
Proof
  rpt strip_tac >> simp [CL_reduceProjCore_CheckM_def] >>
  bind_rel `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >>
      `CL_Env_findProjQ env2 sn i = CL_Env_findProjQ env1 sn i`
        by metis_tac [CL_Verify_EnvExt_findProj] >> simp [] >>
      Cases_on `CL_Env_findProjQ env1 sn i` >> none_rel >>
      rename1 `CL_Expr_getAppFn e` >> Cases_on `CL_Expr_getAppFn e` >> none_rel >>
      rename1 `CL_Expr_getAppFn e = CL_Expr_const k us` >>
      `CL_Env_findQ env2 k = CL_Env_findQ env1 k` by head_lookup >>
      ite_rel >> none_rel >> gvs [CL_projCertAt_def, CL_projCert_def] >>
      ite_rel >> none_rel >> irule ok_rel >> simp [CL_Verify_ResO_def] >>
      irule CL_Verify_res_getD >> simp [CL_Verify_res_bvar] >>
      metis_tac [CL_Verify_res_getAppArgs]) >>
  metis_tac [CL_Verify_projLitToCtor_rel]
QED
