Theory CL3_Verify_EnvExt_Rel_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Level CLT3_Kernel_Core CLT3_Kernel_PropRead CLT_Kernel_PropRead CLT_Kernel_ExprOps
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2
  CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5 CL3_Kernel_CoreDefs_1
  CL3_Verify_EnvExt_Rel_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val rel_bind_rule = SIMP_RULE bool_ss [AND_IMP_INTRO] CL_Verify_Rel_bind;
fun bind_using q tac =
  match_mp_tac (ISPECL [``CL_Verify_TT``, q] rel_bind_rule) >>
  conj_tac >- tac >> gen_tac >> disch_tac >> BETA_TAC;
val bindRes = bind_using ``CL_Verify_Res env1`` (first_assum match_mp_tac >> asm_rewrite_tac []);
val triv = MATCH_ACCEPT_TAC CL_Verify_Rel_triv;
fun bindTT tac = bind_using ``CL_Verify_TT`` tac;
val same_case = W (fn (_,g) =>
  let val (_,x,_) = TypeBase.dest_case (List.nth (#2 (strip_comb g),1))
  in Cases_on [ANTIQUOTE x] >> simp [] end);
val split_if = IF_CASES_TAC >> asm_rewrite_tac [];

val expose_KR =
  qpat_x_assum `CL_Verify_KR env1 r2 r1` (fn h =>
    assume_tac h >> STRIP_ASSUME_TAC (REWRITE_RULE [CL_Verify_KR_def] h));
val use_KR = first_assum (match_mp_tac o SIMP_RULE bool_ss [AND_IMP_INTRO]);

fun ext_simp defs ths =
  qpat_x_assum `CL_Verify_EnvExt env1 env2` (fn hx =>
    assume_tac hx >> asm_simp_tac (srw_ss()) (defs @ map (fn th => MATCH_MP th hx) ths));

(* Lean: ConLeche.Verify.proofIrrel_rel  Verify_EnvExt_Rel.lean:163 *)
Theorem CL_Verify_proofIrrel_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (CL_proofIrrel_CheckM r2 d a b) (CL_proofIrrel_CheckM r1 d a b))
Proof
  rw [CL_Verify_KR_def, CL_proofIrrel_CheckM_def] >>
  bindRes >> bindRes >> bindRes >> same_case >> TRY triv >>
  bindTT triv >> bindRes >> bindRes >> bindRes >> same_case >> triv
QED

(* Lean: ConLeche.Verify.propIrrel_rel  Verify_EnvExt_Rel.lean:178 *)
Theorem CL_Verify_propIrrel_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_propIrrel_CheckM r2 env2 d a b) (CL_propIrrel_CheckM r1 env1 d a b)))
Proof
  rpt strip_tac >>
  ext_simp [CL_propIrrel_CheckM_def] [CL_Verify_notProofFast_ext,
    CL_Verify_isProofFast_ext] >>
  split_if >> TRY triv >> split_if >> TRY triv >>
  fs [CL_Verify_KR_def] >>
  bindRes >> bindRes >> bindRes >> same_case >> TRY triv >>
  bindTT triv >> bindRes >> bindRes >> bindRes >> same_case >> triv
QED

(* Lean: ConLeche.Verify.structEtaCertWith_rel  Verify_EnvExt_Rel.lean:195 *)
Theorem CL_Verify_structEtaCertWith_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Res env1 wtb ==>
          CL_Verify_Rel CL_Verify_TT (CL_structEtaCertWith_CheckM r2 env2 d a b wtb)
            (CL_structEtaCertWith_CheckM r1 env1 d a b wtb)))
Proof
  rpt strip_tac >> simp [CL_structEtaCertWith_CheckM_def] >>
  same_case >> TRY triv >>
  rename1 `CL_Expr_getAppFn a = CL_Expr_const c us` >>
  `IS_SOME (CL_Env_findQ env1 c)` by metis_tac [CL_Verify_res_head] >>
  `CL_Env_findQ env2 c = CL_Env_findQ env1 c` by metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  asm_rewrite_tac [] >> same_case >> TRY triv >> same_case >> TRY triv >>
  split_if >> TRY triv >> same_case >> TRY triv >>
  rename1 `CL_Expr_getAppFn wtb = CL_Expr_const tc tus` >>
  `IS_SOME (CL_Env_findQ env1 tc)` by metis_tac [CL_Verify_res_head] >>
  `CL_Env_findQ env2 tc = CL_Env_findQ env1 tc` by metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  `CL_Env_findTableQ env2 tc = CL_Env_findTableQ env1 tc` by metis_tac [CL_Verify_EnvExt_def] >>
  asm_rewrite_tac [] >> same_case >> TRY triv >> same_case >> TRY triv >>
  same_case >> TRY triv >> split_if >> TRY triv >>
  `!x. MEM x (CL_Expr_getAppArgs a) ==> CL_Verify_Res env1 x`
    by metis_tac [CL_Verify_res_getAppArgs] >>
  `!x. MEM x (CL_Expr_getAppArgs wtb) ==> CL_Verify_Res env1 x`
    by metis_tac [CL_Verify_res_getAppArgs] >>
  bindTT triv >> split_if >> TRY triv >>
  bindTT (irule CL_Verify_defEqList_rel >> metis_tac [CL_Verify_res_take]) >>
  split_if >> TRY triv >>
  irule CL_Verify_defEqList_rel >> metis_tac [CL_Verify_res_drop, CL_Verify_res_etaProjs]
QED

(* Lean: ConLeche.Verify.structEtaFull_rel  Verify_EnvExt_Rel.lean:239 *)
Theorem CL_Verify_structEtaFull_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_structEtaFull_CheckM r2 env2 d a b)
            (CL_structEtaFull_CheckM r1 env1 d a b)))
Proof
  rpt strip_tac >>
  ext_simp [CL_structEtaFull_CheckM_def] [CL_Verify_etaCtorShape_ext] >>
  split_if >> TRY triv >>
  fs [CL_Verify_KR_def] >> bindRes >> bindRes >>
  metis_tac [CL_Verify_structEtaCertWith_rel, CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.structEtaExpand_rel  Verify_EnvExt_Rel.lean:249 *)
Theorem CL_Verify_structEtaExpand_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Res env1 t ==>
       CL_Verify_Rel CL_Verify_TT (CL_structEtaExpand_CheckM r2 env2 k d a b t)
         (CL_structEtaExpand_CheckM r1 env1 k d a b t))
Proof
  rpt gen_tac >> ntac 2 strip_tac >> Induct_on `k` >> rpt strip_tac
  >- (simp [CL_structEtaExpand_CheckM_def] >> metis_tac [CL_Verify_structEtaFull_rel]) >>
  Cases_on `t` >> fs [CL_structEtaExpand_CheckM_def, CL_Verify_res_forall] >> TRY triv >>
  first_x_assum irule >> simp [CL_Verify_res_app, CL_Verify_res_fvar, CL_Verify_res_open]
QED

(* Lean: ConLeche.Verify.structEtaCert_rel  Verify_EnvExt_Rel.lean:262 *)
Theorem CL_Verify_structEtaCert_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_structEtaCert_CheckM r2 env2 d a b)
            (CL_structEtaCert_CheckM r1 env1 d a b)))
Proof
  rpt strip_tac >>
  ext_simp [CL_structEtaCert_CheckM_def] [CL_Verify_etaCtorShape_ext,
    CL_Verify_etaCtorPartial_ext] >>
  split_if
  >- metis_tac [CL_Verify_structEtaFull_rel] >>
  same_case >> TRY triv >> split_if >> TRY triv >>
  expose_KR >>
  bindRes >> bindRes >> bindTT (use_KR >> asm_rewrite_tac []) >>
  split_if >> TRY triv >> metis_tac [CL_Verify_structEtaExpand_rel]
QED

(* Lean: ConLeche.Verify.isPropType_rel  Verify_EnvExt_Rel.lean:277 *)
Theorem CL_Verify_isPropType_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (TT:CL_Expr).
       CL_Verify_Res env1 TT ==>
       CL_Verify_Rel CL_Verify_TT (CL_isPropType_CheckM r2 d TT) (CL_isPropType_CheckM r1 d TT))
Proof
  rw [CL_Verify_KR_def, CL_isPropType_CheckM_def] >>
  bindRes >> bindRes >> same_case >> triv
QED

(* Lean: ConLeche.Verify.unitLikeFields_rel  Verify_EnvExt_Rel.lean:286 *)
Theorem CL_Verify_unitLikeFields_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(ul2:num -> CL_Expr -> (CL_CheckError, bool) CL_Except) (ul1:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
       (!(d:num) (e:CL_Expr). CL_Verify_Res env1 e ==> CL_Verify_Rel CL_Verify_TT (ul2 d e) (ul1 d e)) ==>
       (!(n:num) (d:num) (t:CL_Expr).
          CL_Verify_Res env1 t ==>
          CL_Verify_Rel CL_Verify_TT (CL_unitLikeFields_CheckM r2 ul2 n d t)
            (CL_unitLikeFields_CheckM r1 ul1 n d t)))
Proof
  ntac 3 gen_tac >> strip_tac >> ntac 2 gen_tac >> strip_tac >>
  Induct_on `n` >> rpt strip_tac
  >- simp [CL_unitLikeFields_CheckM_def, CL_Verify_Rel_triv] >>
  Cases_on `t` >> fs [CL_unitLikeFields_CheckM_def, CL_Verify_res_forall] >> TRY triv >>
  bindTT (metis_tac [CL_Verify_isPropType_rel]) >> split_if
  >- (first_assum match_mp_tac >> metis_tac [CL_Verify_res_open]) >>
  bindTT (use_KR >> asm_rewrite_tac []) >> split_if >> TRY triv >>
  first_assum match_mp_tac >> metis_tac [CL_Verify_res_open]
QED

(* Lean: ConLeche.Verify.unitLikeStruct_rel  Verify_EnvExt_Rel.lean:301 *)
Theorem CL_Verify_unitLikeStruct_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(ul2:num -> CL_Expr -> (CL_CheckError, bool) CL_Except) (ul1:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
          (!(d1:num) (e:CL_Expr). CL_Verify_Res env1 e ==> CL_Verify_Rel CL_Verify_TT (ul2 d1 e) (ul1 d1 e)) ==>
          (!(w:CL_Expr).
             CL_Verify_Res env1 w ==>
             CL_Verify_Rel CL_Verify_TT (CL_unitLikeStruct_CheckM r2 ul2 env2 d w)
               (CL_unitLikeStruct_CheckM r1 ul1 env1 d w))))
Proof
  rpt strip_tac >>
  ext_simp [CL_unitLikeStruct_CheckM_def] [CL_Verify_unitLikeShape_ext] >>
  same_case >> TRY triv >> rename1 `CL_unitLikeShape env1 w = SOME p` >> PairCases_on `p` >>
  fs [] >> metis_tac [CL_Verify_unitLikeFields_rel, CL_Verify_res_unitLikeShape]
QED

(* Lean: ConLeche.Verify.unitLikeLoop_rel  Verify_EnvExt_Rel.lean:313 *)
Theorem CL_Verify_unitLikeLoop_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(f:num) (d:num) (TT:CL_Expr).
       CL_Verify_Res env1 TT ==>
       CL_Verify_Rel CL_Verify_TT (CL_unitLikeLoop_CheckM r2 env2 f d TT)
         (CL_unitLikeLoop_CheckM r1 env1 f d TT))
Proof
  ntac 4 gen_tac >> ntac 2 strip_tac >> Induct_on `f` >> rpt strip_tac
  >- simp [CL_unitLikeLoop_CheckM_def, CL_Verify_Rel_triv] >>
  simp [Once CL_unitLikeLoop_CheckM_def] >>
  simp [Once CL_unitLikeLoop_CheckM_def] >>
  expose_KR >> bindRes >> same_case >>
  TRY (irule CL_Verify_unitLikeStruct_rel >> asm_rewrite_tac [] >> NO_TAC) >>
  TRY (irule CL_Verify_unitLikeStruct_rel >> simp [] >> metis_tac []) >>
  fs [CL_Verify_res_forall] >> first_assum match_mp_tac >> metis_tac [CL_Verify_res_open]
QED

(* Lean: ConLeche.Verify.structUnitCert_rel  Verify_EnvExt_Rel.lean:327 *)
Theorem CL_Verify_structUnitCert_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_structUnitCert_CheckM r2 env2 d a b)
            (CL_structUnitCert_CheckM r1 env1 d a b)))
Proof
  rpt strip_tac >> simp [CL_structUnitCert_CheckM_def] >>
  expose_KR >> bindRes >> bindRes >>
  split_if >> TRY triv >> bindTT (metis_tac [CL_Verify_unitLikeLoop_rel]) >>
  split_if >> TRY triv >> bindRes >> bindRes >> split_if >> TRY triv >>
  (use_KR >> asm_rewrite_tac [])
QED

(* Lean: ConLeche.Verify.etaCert_rel  Verify_EnvExt_Rel.lean:338 *)
Theorem CL_Verify_etaCert_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mode:CL_CheckMode) (ty1:CL_Expr) (body1:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 ty1 ==>
       CL_Verify_Res env1 body1 ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (CL_etaCert_CheckM mode r2 env2 d ty1 body1 b)
         (CL_etaCert_CheckM mode r1 env1 d ty1 body1 b))
Proof
  rw [CL_Verify_KR_def, CL_etaCert_CheckM_def] >>
  split_if >> TRY triv >> bindRes >> bindRes >> same_case >> TRY triv >>
  fs [CL_Verify_res_forall] >>
  bindTT (use_KR >> asm_rewrite_tac []) >> split_if >> TRY triv >>
  bindTT (use_KR >> asm_simp_tac (srw_ss()) [CL_Verify_res_app, CL_Verify_res_fvar, CL_Verify_res_open]) >>
  split_if >> TRY triv >> simp [] >> split_if >> TRY triv >>
  bind_using ``CL_Verify_Res env1`` (use_KR >> asm_simp_tac (srw_ss()) [CL_Verify_res_open]) >>
  bindTT (use_KR >> asm_simp_tac (srw_ss()) [CL_Verify_res_open]) >> triv
QED

(* Lean: ConLeche.Verify.stuckIrrel_rel  Verify_EnvExt_Rel.lean:362 *)
Theorem CL_Verify_stuckIrrel_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num).
       CL_Verify_EnvExt env1 env2 ==>
       (!(a:CL_Expr) (b:CL_Expr).
          CL_Verify_Res env1 a ==>
          CL_Verify_Res env1 b ==>
          CL_Verify_Rel CL_Verify_TT (CL_stuckIrrel_CheckM r2 env2 d a b)
            (CL_stuckIrrel_CheckM r1 env1 d a b)))
Proof
  rpt strip_tac >> simp [CL_stuckIrrel_CheckM_def] >>
  bindTT (metis_tac [CL_Verify_structEtaCert_rel]) >> split_if >> TRY triv >>
  bindTT (metis_tac [CL_Verify_structEtaCert_rel]) >> split_if >> TRY triv >>
  bindTT (metis_tac [CL_Verify_structUnitCert_rel]) >> split_if >> TRY triv >>
  metis_tac [CL_Verify_proofIrrel_rel]
QED

(* Lean: ConLeche.Verify.formerSortLoop_rel  Verify_EnvExt_Rel.lean:373 *)
Theorem CL_Verify_formerSortLoop_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(n:num) (d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_Verify_Rel CL_Verify_TT (CL_formerSortLoop_CheckM r2.whnf d n e)
         (CL_formerSortLoop_CheckM r1.whnf d n e))
Proof
  ntac 3 gen_tac >> strip_tac >> expose_KR >>
  Induct_on `n` >> rpt strip_tac >>
  simp [Once CL_formerSortLoop_CheckM_def] >> simp [Once CL_formerSortLoop_CheckM_def] >>
  bindRes >> same_case >> TRY triv >>
  fs [CL_Verify_res_forall] >> first_assum match_mp_tac >> metis_tac [CL_Verify_res_open]
QED
