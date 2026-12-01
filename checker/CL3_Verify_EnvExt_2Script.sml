Theory CL3_Verify_EnvExt_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Basis_Names CLT_Kernel_Level CL3_Kernel_CheckerBase_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3
  CL3_Verify_EnvExt_Whnf_1 CL3_Verify_EnvExt_Whnf_2 CL3_Verify_EnvExt_Whnf_3 CL3_Verify_EnvExt_Whnf_4
  CL3_Verify_EnvExt_Whnf_5 CL3_Kernel_CoreDefs_1 CL3_Verify_EnvExt_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val ext2_bind_rule = prove (
  “!P Q x2 x1 k2 k1.
    CL_Verify_Rel Q x2 x1 /\ (!y. Q y ==> CL_Verify_Rel P (k2 y) (k1 y)) ==>
    CL_Verify_Rel P (CL_Except_bind x2 k2) (CL_Except_bind x1 k1)”,
  metis_tac [CL_Verify_Rel_bind]);

fun ext2_bind q tac =
  BETA_TAC >> irule ext2_bind_rule >> qexists_tac q >> conj_tac >> W (fn (_,w) => if is_forall w then ALL_TAC else tac);

val ext2_ite = BETA_TAC >> match_mp_tac (SIMP_RULE bool_ss [AND_IMP_INTRO] CL_Verify_Rel_ite) >> conj_tac >> disch_tac;
val ext2_ok = simp [CL_Verify_Rel_ok, CL_Verify_TT_def,
                    CL_Verify_LazyResRes_def];
val ext2_kr = map DISCH_ALL
  (CONJUNCTS (UNDISCH (fst (EQ_IMP_RULE (SPEC_ALL CL_Verify_KR_def)))));
val ext2_whnfCore = List.nth (ext2_kr, 0);
val ext2_whnf = List.nth (ext2_kr, 1);
val ext2_defeq_rule = List.nth (ext2_kr, 4);
val ext2_defeq = metis_tac [ext2_defeq_rule];

fun ext2_consequent t =
  if is_forall t then ext2_consequent (snd (dest_forall t))
  else if is_imp t then ext2_consequent (snd (dest_imp t)) else t;

fun ext2_apply th facts = W (fn (_,w) =>
  if can (match_term (ext2_consequent (concl th))) w
  then metis_tac (th :: facts) else NO_TAC);

(* Lean: ConLeche.Verify.lazyDeltaReduction_rel  Verify_EnvExt.lean:266 *)
Theorem CL_Verify_lazyDeltaReduction_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(eager:bool) (n:num) (a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel (CL_Verify_LazyResRes env1)
            (CL_lazyDeltaReduction_CheckM mode eager r2 env2 d n a b)
            (CL_lazyDeltaReduction_CheckM mode eager r1 env1 d n a b)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on `n` >> simp [CL_lazyDeltaReduction_CheckM_def, CL_Verify_Rel_err] >>
  rpt strip_tac >>
  ext2_bind `CL_Verify_TT` (metis_tac [CL_Verify_defeqOffset_rel]) >>
  qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_TT_def] >> TRY (ext2_ok >> NO_TAC) >>
  ext2_bind `CL_Verify_ResO env1`
    (ext2_ite >- metis_tac [CL_Verify_reduceNat_rel] >>
     simp [CL_Verify_Rel_ok, CL_Verify_resO_none]) >>
  qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_ResO_def] >> rpt strip_tac
  >- (ext2_bind `CL_Verify_ResO env1`
        (ext2_ite >- metis_tac [CL_Verify_reduceNat_rel] >>
         simp [CL_Verify_Rel_ok, CL_Verify_resO_none]) >>
      qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_ResO_def] >> rpt strip_tac
      >- (ext2_bind `CL_Verify_DeltaRes env1` (metis_tac [CL_Verify_lazyDeltaStep_rel]) >>
          qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_DeltaRes_def] >>
          TRY (ext2_ok >> NO_TAC) >> metis_tac []) >>
      ext2_bind `CL_Verify_TT` ext2_defeq >> ext2_ok) >>
  ext2_bind `CL_Verify_TT` ext2_defeq >> ext2_ok
QED

(* Lean: ConLeche.Verify.lazyDeltaProjReduction_rel  Verify_EnvExt.lean:301 *)
Theorem CL_Verify_lazyDeltaProjReduction_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(sn:CL_Name) (i:num).
          IS_SOME (CL_Env_findQ env1 sn) ==>
          (!(n:num) (a:CL_Expr) (b:CL_Expr).
             CL_Verify_Res env1 a ==>
             CL_Verify_Res env1 b ==>
             CL_Verify_Rel CL_Verify_TT (CL_lazyDeltaProjReduction_CheckM mode r2 env2 d sn i n a b)
               (CL_lazyDeltaProjReduction_CheckM mode r1 env1 d sn i n a b))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  Induct_on `n` >> simp [CL_lazyDeltaProjReduction_CheckM_def, CL_Verify_Rel_err] >>
  rpt strip_tac >>
  ext2_bind `CL_Verify_DeltaRes env1` (metis_tac [CL_Verify_lazyDeltaStep_rel]) >>
  qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_DeltaRes_def] >>
  TRY (ext2_ok >> NO_TAC) >> TRY (strip_tac >> first_x_assum irule >> simp [] >> NO_TAC) >>
  ext2_bind `CL_Verify_ResO env1` (metis_tac [CL_Verify_reduceProjCore_rel]) >>
  qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_ResO_def] >> rpt strip_tac >>
  TRY (ext2_defeq >> NO_TAC) >>
  ext2_bind `CL_Verify_ResO env1` (metis_tac [CL_Verify_reduceProjCore_rel]) >>
  qx_gen_tac `y` >> Cases_on `y` >> simp [CL_Verify_ResO_def] >> rpt strip_tac >> ext2_defeq
QED

(* Lean: ConLeche.Verify.defeqProjPair_rel  Verify_EnvExt.lean:337 *)
Theorem CL_Verify_defeqProjPair_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_defeqProjPair_CheckM mode r2 env2 d a b)
            (CL_defeqProjPair_CheckM mode r1 env1 d a b)))
Proof
  rpt strip_tac >> Cases_on `a` >> Cases_on `b` >>
  simp [CL_defeqProjPair_CheckM_def, CL_Verify_Rel_triv] >>
  ext2_ite >> simp [CL_Verify_Rel_triv] >>
  gvs [CL_Verify_res_proj] >> metis_tac [CL_Verify_lazyDeltaProjReduction_rel]
QED

(* Lean: ConLeche.Verify.defeqStuck_rel  Verify_EnvExt.lean:345 *)
Theorem CL_Verify_defeqStuck_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_defeqStuck_CheckM mode r2 env2 d a b)
            (CL_defeqStuck_CheckM mode r1 env1 d a b)))
Proof
  rpt strip_tac >>
  `!a b. CL_Verify_Res env1 a /\ CL_Verify_Res env1 b ==>
      CL_Verify_Rel CL_Verify_TT (CL_stuckIrrel_CheckM r2 env2 d a b)
                                (CL_stuckIrrel_CheckM r1 env1 d a b)`
    by metis_tac [CL_Verify_stuckIrrel_rel] >>
  Cases_on `a` >> Cases_on `b` >> simp [CL_defeqStuck_CheckM_def] >>
  TRY (first_x_assum irule >> simp [] >> NO_TAC) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp []) >>
  TRY (`CL_strLitStored env2 = CL_strLitStored env1`
       by metis_tac [CL_Verify_strLit_of_res] >> gvs []) >>
  rpt (FIRST [CHANGED_TAC (simp [CL_Verify_Rel_triv]),
             (first_x_assum irule >> simp [] >> NO_TAC),
             ext2_ite,
             ext2_apply ext2_defeq_rule [CL_Verify_res_strLitToConstructor],
             ext2_bind `CL_Verify_TT` (FIRST [simp [CL_Verify_Rel_triv] >> NO_TAC,
                 ext2_apply CL_Verify_etaCert_rel [CL_Verify_res_lam],
                 ext2_apply ext2_defeq_rule [CL_Verify_res_getAppFn],
                 ext2_apply CL_Verify_defEqList_rel [CL_Verify_res_getAppArgs]]),
             (gen_tac >> simp [CL_Verify_TT_def])])
QED

(* Lean: ConLeche.Verify.defeqLazy_rel  Verify_EnvExt.lean:424 *)
Theorem CL_Verify_defeqLazy_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(eager:bool) (a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_defeqLazy_CheckM mode eager r2 env2 d a b)
            (CL_defeqLazy_CheckM mode eager r1 env1 d a b)))
Proof
  rpt strip_tac >> simp [CL_defeqLazy_CheckM_def] >>
  ext2_bind `CL_Verify_TT` (metis_tac [CL_Verify_quickDefEq_rel]) >>
  qx_gen_tac `oq` >> Cases_on `oq` >> simp [CL_Verify_TT_def, CL_Verify_Rel_triv] >>
  ext2_bind `CL_Verify_TT` (metis_tac [CL_Verify_propIrrel_rel]) >>
  qx_gen_tac `propOk` >> simp [CL_Verify_TT_def] >> ext2_ite >- ext2_ok >>
  ext2_bind `CL_Verify_Res env1` (metis_tac [ext2_whnfCore]) >>
  qx_gen_tac `a0` >> strip_tac >>
  ext2_bind `CL_Verify_Res env1` (metis_tac [ext2_whnfCore]) >>
  qx_gen_tac `b0` >> strip_tac >>
  ext2_bind `CL_Verify_TT` (metis_tac [CL_Verify_quickDefEq_rel]) >>
  qx_gen_tac `oq2` >> Cases_on `oq2` >> simp [CL_Verify_TT_def, CL_Verify_Rel_triv] >>
  ext2_bind `CL_Verify_LazyResRes env1` (metis_tac [CL_Verify_lazyDeltaReduction_rel]) >>
  qx_gen_tac `lz` >> Cases_on `lz` >> simp [CL_Verify_LazyResRes_def, CL_Verify_Rel_triv] >>
  strip_tac >> ext2_bind `CL_Verify_TT` (metis_tac [CL_Verify_defeqProjPair_rel]) >>
  qx_gen_tac `projOk` >> simp [CL_Verify_TT_def] >> ext2_ite >- ext2_ok >>
  ext2_ite >- metis_tac [CL_Verify_defeqStuck_rel] >>
  ext2_bind `CL_Verify_Res env1` (metis_tac [ext2_whnfCore]) >>
  qx_gen_tac `a2` >> strip_tac >>
  ext2_bind `CL_Verify_Res env1` (metis_tac [ext2_whnfCore]) >>
  qx_gen_tac `b2` >> strip_tac >> ext2_ite
  >- metis_tac [CL_Verify_defeqStuck_rel] >> ext2_defeq
QED

(* Lean: ConLeche.Verify.defeqBody_rel  Verify_EnvExt.lean:453 *)
Theorem CL_Verify_defeqBody_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode).
       CL_Verify_EnvExt env1 env2 ==>
       (!(eager:bool) (a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_defeqBody_CheckM mode eager r2 env2 d a b)
            (CL_defeqBody_CheckM mode eager r1 env1 d a b)))
Proof
  rpt strip_tac >> simp [CL_defeqBody_CheckM_def] >>
  ext2_ite >- ext2_ok >>
  `CL_ctorTargetFor env2 eager a b = CL_ctorTargetFor env1 eager a b /\
   CL_ctorTargetFor env2 eager b a = CL_ctorTargetFor env1 eager b a`
    by metis_tac [CL_Verify_ctorTargetFor_ext] >>
  simp [] >> rpt (BasicProvers.TOP_CASE_TAC >> simp []) >>
  TRY (metis_tac [CL_Verify_defeqLazy_rel] >> NO_TAC) >>
  ext2_bind `CL_Verify_Res env1` (metis_tac [ext2_whnf]) >>
  qx_gen_tac `w` >> strip_tac >>
  `!c. CL_ctorHeadAgainst env2 c w = CL_ctorHeadAgainst env1 c w`
    by metis_tac [CL_Verify_ctorHeadAgainst_ext] >>
  simp [] >> rpt (BasicProvers.TOP_CASE_TAC >> simp [CL_Verify_Rel_triv]) >>
  metis_tac [CL_Verify_defeqLazy_rel]
QED
