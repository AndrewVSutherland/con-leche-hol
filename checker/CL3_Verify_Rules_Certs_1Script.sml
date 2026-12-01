Theory CL3_Verify_Rules_Certs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Rules_Rel
  CLT_Kernel_Env CLT_Kernel_Level CLT_Kernel_PropRead CLT_Kernel_CoreDefs CLT3_Kernel_Core
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Rules_Defs_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.iotaCertsFull_bridge  Verify_Rules_Certs.lean:33 *)
Theorem CL_Rules_iotaCertsFull_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferBridge mu eager env fuel ==>
    (!(d:num) (ty:CL_Expr) (args:CL_Expr list).
       CL_iotaCertsFullFueled mu eager env fuel d ty args = CL_Except_ok T ==> CL_Rules_CertsF env d ty args)
Proof
  rw [CL_Rules_DefEqBridge_def, CL_Rules_InferBridge_def] >>
  pop_assum mp_tac >> qid_spec_tac `ty` >> Induct_on `args` >- simp [CL_Rules_CertsF_nil] >>
  Cases_on `ty` >>
  TRY (simp [CL_iotaCertsFullFueled_def, CL_iotaCertsFull_CheckM_def] >> NO_TAC) >>
  rpt strip_tac >> drule CL_iotaCertsFull_step_inv >> strip_tac >>
  irule CL_Rules_CertsF_cert >> metis_tac []
QED

(* Lean: ConLeche.Rules.defEqList_bridge  Verify_Rules_Certs.lean:54 *)
Theorem CL_Rules_defEqList_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_DefEqBridge mu eager env fuel ==>
    (!(d:num) (ass:CL_Expr list) (bs:CL_Expr list).
       CL_defEqListFueled mu eager env fuel d ass bs = CL_Except_ok T ==> CL_Rules_DefEqList env d ass bs)
Proof
  rw [CL_Rules_DefEqBridge_def] >>
  pop_assum mp_tac >> qid_spec_tac `bs` >> Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_Rules_DefEqList_nil] >>
  TRY (simp [CL_defEqListFueled_def, CL_defEqList_CheckM_def] >> NO_TAC) >>
  rpt strip_tac >> drule CL_defEqList_step_inv >> strip_tac >>
  irule CL_Rules_DefEqList_cons >> metis_tac []
QED

(* Lean: ConLeche.Rules.proofIrrel_bridge  Verify_Rules_Certs.lean:76 *)
Theorem CL_Rules_proofIrrel_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_proofIrrelFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rw [CL_Rules_WhnfBridge_def] >>
  drule CL_proofIrrel_inv >> strip_tac >>
  irule CL_Rules_DefEq_proofIrrel >>
  metis_tac [CL_Rules_inferTypeIO_bridge]
QED

(* Lean: ConLeche.Rules.propIrrel_bridge  Verify_Rules_Certs.lean:88 *)
Theorem CL_Rules_propIrrel_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_propIrrelFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rw [CL_Rules_WhnfBridge_def] >>
  drule CL_propIrrel_inv >> strip_tac
  >- simp [CL_Rules_DefEq_proofFast] >>
  irule CL_Rules_DefEq_proofIrrel >>
  metis_tac [CL_Rules_inferTypeIO_bridge]
QED

(* Lean: ConLeche.Rules.structEtaCertWith_bridge  Verify_Rules_Certs.lean:102 *)
Theorem CL_Rules_structEtaCertWith_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (tb:CL_Expr) (wtb:CL_Expr).
       CL_inferTypeIO mu eager env fuel d b = CL_Except_ok tb ==>
       CL_whnf mu eager env fuel d tb = CL_Except_ok wtb ==>
       CL_structEtaCertWithFueled mu eager env fuel d a b wtb = CL_Except_ok T ==>
       CL_Rules_DefEq env d a b)
Proof
  rw [CL_Rules_WhnfBridge_def] >>
  drule CL_structEtaCertWith_inv >> strip_tac >>
  irule CL_Rules_DefEq_structEta >>
  metis_tac [CL_Rules_inferTypeIO_bridge, CL_Rules_defEqList_bridge]
QED

(* Lean: ConLeche.Rules.structEtaFull_bridge  Verify_Rules_Certs.lean:120 *)
Theorem CL_Rules_structEtaFull_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_structEtaFullFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >> drule CL_structEtaFull_inv >> strip_tac >>
  metis_tac [CL_Rules_structEtaCertWith_bridge]
QED

(* Lean: ConLeche.Rules.structEtaExpand_bridge  Verify_Rules_Certs.lean:130 *)
Theorem CL_Rules_structEtaExpand_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
       CL_structEtaExpandFueled mu eager env fuel k d a b t = CL_Except_ok T ==>
       CL_Rules_DefEqExpand env d a b t)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  Induct_on `k`
  >- (simp [CL_structEtaExpandFueled_def, CL_structEtaExpand_CheckM_def,
            GSYM CL_structEtaFullFueled_def] >> rpt strip_tac >>
      irule CL_Rules_DefEqExpand_done >> metis_tac [CL_Rules_structEtaFull_bridge]) >>
  simp [ADD1] >> rpt strip_tac >>
  drule CL_structEtaExpand_succ_inv >> strip_tac >> gvs [] >>
  irule CL_Rules_DefEqExpand_step >> metis_tac []
QED

(* Lean: ConLeche.Rules.structEtaCert_bridge  Verify_Rules_Certs.lean:143 *)
Theorem CL_Rules_structEtaCert_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_structEtaCertFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rpt strip_tac >> drule CL_structEtaCert_inv >> strip_tac
  >- metis_tac [CL_Rules_structEtaFull_bridge] >>
  irule CL_Rules_DefEq_etaExpand >>
  metis_tac [CL_Rules_inferTypeIO_bridge, CL_Rules_DefEqBridge_def,
             CL_Rules_structEtaExpand_bridge]
QED

(* Lean: ConLeche.Rules.isPropType_bridge  Verify_Rules_Certs.lean:155 *)
Theorem CL_Rules_isPropType_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (TT:CL_Expr).
       CL_isPropTypeFueled mu eager env fuel d TT = CL_Except_ok T ==>
       (?(tt:CL_Expr) (u:CL_Level).
          CL_Rules_Infer env CL_Rules_Grade_io d TT tt /\
          CL_Rules_Red env d tt (CL_Expr_sort u) /\
          CL_Level_isEquiv u CL_Level_zero = SOME T))
Proof
  rw [CL_Rules_WhnfBridge_def] >> drule CL_isPropType_inv >> strip_tac >>
  metis_tac [CL_Rules_inferTypeIO_bridge]
QED

(* Lean: ConLeche.Rules.unitLikeFields_bridge  Verify_Rules_Certs.lean:164 *)
Theorem CL_Rules_unitLikeFields_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
       (!(d:num) (e:CL_Expr). ul d e = CL_Except_ok T ==> CL_Rules_UnitLike env d e) ==>
       (!(n:num) (d:num) (t:CL_Expr).
          CL_unitLikeFields_CheckM (CL_pureFns mu eager env fuel) ul n d t = CL_Except_ok T ==>
          CL_Rules_UnitFields env d t n))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >> disch_tac >>
  Induct_on `n` >- simp [CL_Rules_UnitFields_nil] >>
  simp [ADD1] >> rpt strip_tac >>
  drule CL_unitLikeFields_succ_inv >> strip_tac >> gvs []
  >- (drule_all CL_Rules_isPropType_bridge >> strip_tac >>
      irule CL_Rules_UnitFields_prop >> metis_tac []) >>
  irule CL_Rules_UnitFields_unit >> metis_tac []
QED

(* Lean: ConLeche.Rules.unitLikeStruct_bridge  Verify_Rules_Certs.lean:180 *)
Theorem CL_Rules_unitLikeStruct_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except).
       (!(d:num) (e:CL_Expr). ul d e = CL_Except_ok T ==> CL_Rules_UnitLike env d e) ==>
       (!(d:num) (TT:CL_Expr) (w:CL_Expr).
          CL_Rules_Red env d TT w ==>
          CL_unitLikeStruct_CheckM (CL_pureFns mu eager env fuel) ul env d w = CL_Except_ok T ==>
          CL_Rules_UnitLike env d TT))
Proof
  rpt strip_tac >> drule CL_unitLikeStruct_inv >> strip_tac >>
  irule CL_Rules_UnitLike_struct >> metis_tac [CL_Rules_unitLikeFields_bridge]
QED

(* Lean: ConLeche.Rules.unitLikeLoop_bridge  Verify_Rules_Certs.lean:191 *)
Theorem CL_Rules_unitLikeLoop_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(f:num) (d:num) (TT:CL_Expr).
       CL_unitLikeLoopFueled mu eager env fuel f d TT = CL_Except_ok T ==> CL_Rules_UnitLike env d TT)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  Induct_on `f`
  >- simp [CL_unitLikeLoopFueled_def, CL_unitLikeLoop_CheckM_def] >>
  simp [ADD1] >> rpt strip_tac >>
  drule CL_unitLikeLoop_succ_inv >> strip_tac >> gvs []
  >- (irule CL_Rules_UnitLike_pi >> metis_tac [CL_Rules_WhnfBridge_def]) >>
  metis_tac [CL_Rules_unitLikeStruct_bridge, CL_Rules_WhnfBridge_def]
QED

(* Lean: ConLeche.Rules.structUnitCert_bridge  Verify_Rules_Certs.lean:205 *)
Theorem CL_Rules_structUnitCert_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_structUnitCertFueled mu eager env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b)
Proof
  rw [CL_Rules_WhnfBridge_def, CL_Rules_DefEqBridge_def] >>
  drule CL_structUnitCert_inv >> strip_tac >>
  rename1 `CL_inferTypeIO mu eager env fuel d a = CL_Except_ok ta` >>
  rename1 `CL_whnf mu eager env fuel d ta = CL_Except_ok wta` >>
  rename1 `CL_inferTypeIO mu eager env fuel d b = CL_Except_ok tb` >>
  rename1 `CL_whnf mu eager env fuel d tb = CL_Except_ok wtb` >>
  `CL_Rules_UnitLike env d wta` by
    (qspecl_then [`mu`, `eager`, `env`, `fuel`] mp_tac CL_Rules_unitLikeLoop_bridge >>
     simp [CL_Rules_WhnfBridge_def] >>
     disch_then (qspecl_then [`CL_unitLikeFuel`, `d`, `wta`] mp_tac) >> simp []) >>
  irule CL_Rules_DefEq_unitLike >>
  metis_tac [CL_Rules_inferTypeIO_bridge]
QED

(* Lean: ConLeche.Rules.etaCert_bridge  Verify_Rules_Certs.lean:216 *)
Theorem CL_Rules_etaCert_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (ty:CL_Expr) (body:CL_Expr) (b:CL_Expr).
       CL_etaCertFueled CL_CheckMode_verified eager env fuel d ty body b = CL_Except_ok T ==>
       CL_Rules_DefEq env d (CL_Expr_lam ty body) b)
Proof
  rw [CL_Rules_WhnfBridge_def, CL_Rules_DefEqBridge_def, CL_Rules_InferBridge_def] >>
  drule CL_etaCert_inv >>
  simp [CL_CheckMode_verifiedChecks_def] >> strip_tac >>
  irule CL_Rules_DefEq_eta >> metis_tac [CL_Rules_inferTypeIO_bridge]
QED
