Theory CL3_Verify_Cached_GenRecC_14
Ancestors
  CL3_Verify_Mono_3
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Name CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_ExprOps CLT3_Cached_CheckerC CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase
  CLT_Verify_EnvWF CLT3_Kernel_Inductives_BlockShape CLT3_Cached_StateC CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_ClassRead CL_Kernel_Name_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3
  CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6
  CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genrec14_ok_if:
  CL_FueledM_ok x /\ CL_FueledM_ok y ==> CL_FueledM_ok (if b then x else y)
Proof
  Cases_on `b` >> simp []
QED

Theorem genrec14_checker_ops_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d a) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono]
QED

fun genrec14_mono simps =
  rpt (FIRST [simp (CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: simps) >> NO_TAC,
              irule CL_FueledM_ok_bind >> conj_tac,
              irule genrec14_ok_if >> conj_tac,
              gen_tac >> BETA_TAC]);

Theorem genrec14_targetParams_ok:
  !xs ys env d absM pfvs.
    CL_FueledM_ok (CL_targetParamsDefEq_FueledM (CL_fueledOpsM mode) env d absM pfvs xs ys)
Proof
  Induct >> Cases_on `ys` >>
  simp [CL_targetParamsDefEq_FueledM_def, CL_FueledM_ok_pure] >>
  genrec14_mono [genrec14_checker_ops_ok]
QED

Theorem genrec14_targetK53_ok:
  CL_FueledM_ok (CL_targetK53_FueledM (CL_fueledOpsM mode) env p formerTys Mc tele leaf f)
Proof
  simp [CL_targetK53_FueledM_def] >>
  Cases_on `CL_Expr_stripPis (LENGTH tele) f` >> simp [CL_FueledM_ok_pure] >>
  PairCases_on `x` >> simp [] >>
  Cases_on `CL_Expr_getAppFn x1` >> simp [CL_FueledM_ok_pure] >>
  Cases_on `CL_Expr_getAppFn leaf` >>
  rw [CL_targetClassMatch_FueledM_def, CL_FueledM_ok_pure, genrec14_targetParams_ok]
QED

Theorem genrec14_nodes_ok:
  !es. CL_FueledM_ok (CL_classNodesAgree_FueledM (CL_fueledOpsM mode) env p formerTys Mc tele leaf fvs i ctor es)
Proof
  Induct >> simp [CL_classNodesAgree_FueledM_def, CL_FueledM_ok_pure] >>
  Cases_on `oEL i (CL_Option_getD (CL_targetPiDomsWith fvs h.ty) [])` >>
  simp [CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [genrec14_targetK53_ok] >>
  Cases >> simp [CL_FueledM_ok_bind, CL_FueledM_ok_throw]
QED

Theorem genrec14_unwrap_ok:
  CL_FueledM_ok (CL_unwrapOr_FueledM opt err)
Proof
  Cases_on `opt` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_throw, CL_FueledM_ok_pure]
QED

Theorem genrec14_fields_ok:
  !ks i. CL_FueledM_ok (CL_classFieldsAgree_FueledM (CL_fueledOpsM mode) env p formerTys Ms fvs ctor E i ks)
Proof
  Induct >> simp [CL_classFieldsAgree_FueledM_def, CL_FueledM_ok_pure] >>
  Cases_on `h` >> simp [CL_classFieldsAgree_FueledM_def, pairTheory.UNCURRY] >>
  genrec14_mono [genrec14_unwrap_ok, genrec14_nodes_ok]
QED

Theorem genrec14_triple_gen:
  (!s. P s ==> CL_Triple_CheckCM m (\t. t = s) Q) <=> CL_Triple_CheckCM m P Q
Proof
  simp [CL_Triple_CheckCM_run, CL_Triple_CheckCM_def]
QED

Theorem genrec14_triple_pure:
  CL_Triple_CheckCM (CL_StateT_pure a) P (\v s. P s /\ CL_Cached_Runs (CL_FueledM_pure a) v)
Proof
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq]
QED

Theorem genrec14_triple_bind:
  !m k P x f.
  CL_Triple_CheckCM m P (\v s. P s /\ CL_Cached_Runs x v) /\
  (!a. CL_Triple_CheckCM (k a) P (\v s. P s /\ CL_Cached_Runs (f a) v)) /\
  CL_FueledM_ok x /\ (!a. CL_FueledM_ok (f a)) ==>
  CL_Triple_CheckCM (CL_StateT_bind m k) P
     (\v s. P s /\ CL_Cached_Runs (CL_FueledM_bind x f) v)
Proof
  simp [CL_Triple_CheckCM_def, CL_StateT_bind_ok] >>
  metis_tac [CL_Cached_Runs_bind]
QED

Theorem genrec14_triple_unwrap:
  CL_Triple_CheckCM (CL_StateT_bind (CL_unwrapOr opt err) k) P
    (\v s. P s /\ CL_Cached_Runs (CL_FueledM_bind (CL_unwrapOr_FueledM opt err) f) v) <=>
  !a. opt = SOME a ==> CL_Triple_CheckCM (k a) P (\v s. P s /\ CL_Cached_Runs (f a) v)
Proof
  Cases_on `opt` >>
  simp [CL_Triple_CheckCM_def, CL_unwrapOr_def, CL_unwrapOr_FueledM_def,
        CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply,
        CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

Theorem genrec14_minor_ok:
  CL_FueledM_ok (CL_classMinorSlot_FueledM rd c CC)
Proof
  simp [CL_FueledM_ok_def, CL_classMinorSlot_datF]
QED

Theorem genrec14_fieldKinds_ok:
  CL_FueledM_ok (CL_classFieldsOf_FueledM p ctor ihs i fs)
Proof
  simp [CL_FueledM_ok_def, CL_classFieldsOf_datF]
QED

Theorem genrec14_triple_guard:
  CL_Triple_CheckCM (if b then m else CL_StateT_throw err) P
    (\v s. P s /\ CL_Cached_Runs (if b then f else g) v) <=>
  (b ==> CL_Triple_CheckCM m P (\v s. P s /\ CL_Cached_Runs f v))
Proof
  Cases_on `b` >> simp [CL_Triple_CheckCM_def, CL_StateT_throw_apply]
QED

(* Keep unit-valued results and continuations in the form expected by the
   same simulation rules used at the other result types. *)
val _ = temp_delsimps ["one", "FORALL_ONE"];

fun genrec14_cases_field (g as (_, w)) =
  case List.find (fn v => type_of v = ``:CL_ClassField``) (free_vars w) of
    SOME v => Cases_on `^v` g
  | NONE => NO_TAC g;

fun genrec14_bind_tac (g as (_, w)) =
  let
    val (_, [cached, P, post]) = strip_comb w
    val (_, [m, k]) = strip_comb cached
    val body = #2 (strip_abs post)
    val (_, [fx, _]) = strip_comb (snd (dest_conj body))
    val (_, [x, f]) = strip_comb fx
    val rule = CONV_RULE (DEPTH_CONV BETA_CONV)
                 (ISPECL [m, k, P, x, f] genrec14_triple_bind)
  in
    (MATCH_MP_TAC rule >> rpt conj_tac) g
  end handle Bind => NO_TAC g;

fun genrec14_sim simps =
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
  rpt (FIRST [simp (genrec14_triple_pure :: CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: simps) >> NO_TAC,
              CHANGED_TAC (simp [ETA_AX, genrec14_triple_unwrap, genrec14_triple_guard,
                                 CL_StateT_bind_throw, pairTheory.UNCURRY]),
              CHANGED_TAC (CONV_TAC (DEPTH_CONV ETA_CONV)),
              genrec14_bind_tac,
              irule CL_FueledM_ok_bind >> conj_tac,
              irule genrec14_ok_if >> conj_tac,
              CHANGED_TAC (FIRST (map irule simps)),
              CHANGED_TAC (first_x_assum irule),
              gen_tac >> BETA_TAC,
              disch_tac]);

val genrec14_nodes_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classNodesAgreeS_spec);
val genrec14_minor_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classMinorSlotS_spec);
val genrec14_fieldKinds_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classFieldsOfS_spec);

(* Lean: ConLeche.Cached.classFieldsAgreeS_spec  Verify_Cached_GenRecC.lean:428 *)
Theorem CL_Cached_classFieldsAgreeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       CL_Cached_AllWS 0 formerTys ==>
       (!(Ms:CL_TargetMajor list).
          CL_Cached_ListAll CL_Cached_TargetMajScoped Ms ==>
          (!(fvs:CL_Expr list) (ctor:CL_Name) (E:CL_NestCtorNf list) (i:num) (ks:CL_ClassField list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_classFieldsAgree_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  p
                  formerTys
                  Ms
                  fvs
                  ctor
                  E
                  i
                  ks)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:unit) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_classFieldsAgree_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys Ms fvs
                       ctor
                       E
                       i
                       ks)
                    v))))
Proof
  simp [genrec14_triple_gen, ETA_AX] >> rpt strip_tac >>
  qid_spec_tac `i` >> qid_spec_tac `ks` >> Induct >>
  simp [CL_classFieldsAgree_CheckCM_def, CL_classFieldsAgree_FueledM_def, genrec14_triple_pure] >>
  rpt gen_tac >> TRY genrec14_cases_field >> simp [CL_classFieldsAgree_CheckCM_def, CL_classFieldsAgree_FueledM_def,
                        pairTheory.UNCURRY] >>
  genrec14_sim [genrec14_nodes_sim, CL_Cached_targetMajScoped_getD,
                genrec14_nodes_ok, genrec14_fields_ok]
QED

val genrec14_fields_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classFieldsAgreeS_spec);

Theorem genrec14_ctor_ok:
  CL_FueledM_ok (CL_classCtorOf_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c ctor)
Proof
  simp [CL_classCtorOf_FueledM_def, pairTheory.UNCURRY] >>
  genrec14_mono [genrec14_unwrap_ok, genrec14_minor_ok, genrec14_fieldKinds_ok, genrec14_fields_ok]
QED

(* Lean: ConLeche.Cached.classCtorOfS_spec  Verify_Cached_GenRecC.lean:457 *)
Theorem CL_Cached_classCtorOfS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       CL_Cached_AllWS 0 formerTys ==>
       (!(rd:CL_ClassRead) (Ms:CL_TargetMajor list).
          CL_Cached_ListAll CL_Cached_TargetMajScoped Ms ==>
          (!(c:num) (ctor:CL_ConstantVal # num) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_classCtorOf_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p
                  formerTys
                  rd
                  Ms
                  c
                  ctor)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_ClassCtor) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_classCtorOf_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys rd Ms c
                       ctor)
                    v))))
Proof
  simp [genrec14_triple_gen, ETA_AX, CL_classCtorOf_CheckCM_def, CL_classCtorOf_FueledM_def,
        pairTheory.UNCURRY] >>
  genrec14_sim [genrec14_minor_sim, genrec14_fieldKinds_sim, genrec14_fields_sim,
                genrec14_unwrap_ok, genrec14_minor_ok, genrec14_fieldKinds_ok, genrec14_fields_ok]
QED

val genrec14_ctor_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classCtorOfS_spec);

Theorem genrec14_ctors_ok:
  !cs. CL_FueledM_ok (CL_classCtorsOf_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c cs)
Proof
  Induct >> simp [CL_classCtorsOf_FueledM_def, CL_FueledM_ok_pure] >>
  genrec14_mono [genrec14_ctor_ok]
QED

(* Lean: ConLeche.Cached.classCtorsOfS_spec  Verify_Cached_GenRecC.lean:472 *)
Theorem CL_Cached_classCtorsOfS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       CL_Cached_AllWS 0 formerTys ==>
       (!(rd:CL_ClassRead) (Ms:CL_TargetMajor list).
          CL_Cached_ListAll CL_Cached_TargetMajScoped Ms ==>
          (!(c:num) (cs:(CL_ConstantVal # num) list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_classCtorsOf_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p
                  formerTys
                  rd
                  Ms
                  c
                  cs)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_ClassCtor list) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_classCtorsOf_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys rd Ms c cs)
                    v))))
Proof
  simp [genrec14_triple_gen, ETA_AX] >> rpt strip_tac >> Induct_on `cs` >>
  simp [CL_classCtorsOf_CheckCM_def, CL_classCtorsOf_FueledM_def, genrec14_triple_pure] >>
  genrec14_sim [genrec14_ctor_sim, genrec14_ctor_ok, genrec14_ctors_ok]
QED

Theorem genrec14_classes_ok:
  !l c. CL_FueledM_ok (CL_classesCtors_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c l)
Proof
  Induct >> simp [CL_classesCtors_FueledM_def, CL_FueledM_ok_pure] >>
  genrec14_mono [genrec14_ctors_ok]
QED

val genrec14_ctors_sim = CONV_RULE (DEPTH_CONV ETA_CONV) (SIMP_RULE (srw_ss()) [genrec14_triple_gen] CL_Cached_classCtorsOfS_spec);

(* Lean: ConLeche.Cached.classesCtorsS_spec  Verify_Cached_GenRecC.lean:490 *)
Theorem CL_Cached_classesCtorsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       CL_Cached_AllWS 0 formerTys ==>
       (!(rd:CL_ClassRead) (Ms:CL_TargetMajor list).
          CL_Cached_ListAll CL_Cached_TargetMajScoped Ms ==>
          (!(c:num) (l:CL_TargetMajor list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_classesCtors_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p
                  formerTys
                  rd
                  Ms
                  c
                  l)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_ClassCtor list list) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_classesCtors_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys rd Ms c l)
                    v))))
Proof
  simp [genrec14_triple_gen, ETA_AX] >> rpt strip_tac >> qid_spec_tac `c` >> Induct_on `l` >>
  simp [CL_classesCtors_CheckCM_def, CL_classesCtors_FueledM_def, genrec14_triple_pure] >>
  genrec14_sim [genrec14_ctors_sim, genrec14_ctors_ok,
                genrec14_classes_ok]
QED
