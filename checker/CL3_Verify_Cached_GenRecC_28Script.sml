Theory CL3_Verify_Cached_GenRecC_28
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_IndRec CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT3_Cached_StateC CLT3_Cached_CheckerC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Inductives_BlockRec CLT_Verify_EnvWF CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_IndRecC_1 CL3_Verify_Cached_IndRecC_2 CL3_Verify_Cached_IndRecC_3 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_RecCheck_1 CL3_Cached_CheckerC_1
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3
  CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6
  CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8 CL3_Verify_Cached_BlockOverlay_1
  CL3_Verify_Cached_BlockOverlay_2 CL3_Verify_Cached_BlockOverlay_3 CL3_Verify_Cached_BlockOverlay_4
  CL3_Verify_Cached_BlockOverlay_5 CL3_Verify_Cached_BlockOverlay_6 CL3_Verify_Cached_BlockOverlay_7
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27
  CL3_Verify_Mono_3 CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.allWS_types  Verify_Cached_GenRecC.lean:1006 *)
Theorem CL_Cached_allWS_types:
  !(formers:CL_ConstantVal list).
    CL_Cached_ListAll CL_Cached_TyClosed formers ==>
    CL_Cached_AllWS 0 (MAP (\(x:CL_ConstantVal). x.type) formers)
Proof
  rw [CL_Cached_AllWS_def, CL_Cached_ListAll_def,
      CL_Cached_TyClosed_def, MEM_MAP] >> metis_tac []
QED

(* FueledM's Lean subtype guarantees these monotonicity facts. In HOL the
   computations are ordinary functions, so prove closure at each stage. *)
Theorem genrec_ok_targetRecPins[local]:
  CL_FueledM_ok (CL_targetRecPins_FueledM p block)
Proof
  simp [CL_FueledM_ok_def, CL_targetRecPins_datF]
QED

Theorem genrec_ok_core_infer[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d a)
Proof
  rw [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem genrec_ok_core_defeq[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  rw [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_isDefEqCore_mono]
QED

Theorem genrec_ok_core_sort[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d a)
Proof
  rw [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_ensureSortCore_mono]
QED

Theorem genrec_ok_core_whnf[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d a)
Proof
  rw [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_whnf_mono]
QED

Theorem genrec_ok_if[local]:
  CL_FueledM_ok (if c then x else y) <=>
  (c ==> CL_FueledM_ok x) /\ (~c ==> CL_FueledM_ok y)
Proof
  Cases_on `c` >> simp []
QED

Theorem genrec_ok_bind_throw[local]:
  CL_FueledM_ok (CL_FueledM_bind (CL_FueledM_throw e) f)
Proof
  simp [CL_FueledM_ok_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps]
QED

fun genrec_closed tac g =
  case tac g of ([],j) => ([],j) | _ => NO_TAC g;
fun genrec_split_case (asl,w) =
  (TypeBase.dest_case (rand w); BasicProvers.TOP_CASE_TAC (asl,w));
fun genrec_mono ths =
  let val ss = ths @ [LET_THM, CL_FueledM_ok_pure, CL_FueledM_ok_throw,
    genrec_ok_if, genrec_ok_bind_throw, genrec_ok_core_infer,
    genrec_ok_core_defeq, genrec_ok_core_sort, genrec_ok_core_whnf]
  in simp ss >> rpt (FIRST [genrec_closed (fs ss), gen_tac, conj_tac,
    CHANGED_TAC BETA_TAC, match_mp_tac CL_FueledM_ok_bind, disch_tac,
    CHANGED_TAC (pairarg_tac >> fs ss),
    CHANGED_TAC (genrec_split_case >> fs ss)])
  end;

Theorem genrec_ok_unwrapOr[local]:
  !opn err. CL_FueledM_ok (CL_unwrapOr_FueledM opn err)
Proof
  Cases_on `opn` >>
  genrec_mono [CL_unwrapOr_FueledM_def]
QED

Theorem genrec_ok_checkConstantValF[local]:
  CL_FueledM_ok (CL_checkConstantValF_FueledM (CL_fueledOpsM mode) fe cv a b c)
Proof

  genrec_mono [CL_checkConstantValF_FueledM_def]
QED

Theorem genrec_ok_classStreamRecs[local]:
  !rs mode fe. CL_FueledM_ok (CL_classStreamRecs_FueledM (CL_fueledOpsM mode) fe rs)
Proof
  Induct_on `rs` >>
  genrec_mono [CL_classStreamRecs_FueledM_def, genrec_ok_checkConstantValF]
QED

Theorem genrec_ok_targetParamsDefEq[local]:
  !xs mode env d absM pfvs ys. CL_FueledM_ok (CL_targetParamsDefEq_FueledM (CL_fueledOpsM mode) env d absM pfvs xs ys)
Proof
  Induct_on `xs` >> Cases_on `ys` >>
  genrec_mono [CL_targetParamsDefEq_FueledM_def]
QED

Theorem genrec_ok_targetClassMatch[local]:
  CL_FueledM_ok (CL_targetClassMatch_FueledM (CL_fueledOpsM mode) env p ftys pfvs us ds vs es)
Proof

  genrec_mono [CL_targetClassMatch_FueledM_def, genrec_ok_targetParamsDefEq]
QED

Theorem genrec_ok_targetMajorNfs[local]:
  !es mode env p ftys pfvs us ds cs. CL_FueledM_ok (CL_targetMajorNfs_FueledM (CL_fueledOpsM mode) env p ftys pfvs us ds cs es)
Proof
  Induct_on `es` >>
  genrec_mono [CL_targetMajorNfs_FueledM_def, genrec_ok_targetClassMatch]
QED

Theorem genrec_ok_classesNfs[local]:
  !Ms mode env p ftys tbl. CL_FueledM_ok (CL_classesNfs_FueledM (CL_fueledOpsM mode) env p ftys tbl Ms)
Proof
  Induct_on `Ms` >>
  genrec_mono [CL_classesNfs_FueledM_def, genrec_ok_targetMajorNfs]
QED

Theorem genrec_ok_targetK53[local]:
  CL_FueledM_ok (CL_targetK53_FueledM (CL_fueledOpsM mode) env p ftys Mc tele maj f)
Proof

  genrec_mono [CL_targetK53_FueledM_def, genrec_ok_targetClassMatch]
QED

Theorem genrec_ok_classNodesAgree[local]:
  !es mode env p ftys Mc tele leaf fvs i ctor. CL_FueledM_ok (CL_classNodesAgree_FueledM (CL_fueledOpsM mode) env p ftys Mc tele leaf fvs i ctor es)
Proof
  Induct_on `es` >>
  genrec_mono [CL_classNodesAgree_FueledM_def, genrec_ok_targetK53]
QED

Theorem genrec_ok_classFieldsAgree[local]:
  !ks mode env p ftys Ms fvs ctor nf i. CL_FueledM_ok (CL_classFieldsAgree_FueledM (CL_fueledOpsM mode) env p ftys Ms fvs ctor nf i ks)
Proof
  Induct_on `ks` >> TRY (Cases_on `h`) >>
  genrec_mono [CL_classFieldsAgree_FueledM_def, genrec_ok_unwrapOr, genrec_ok_classNodesAgree]
QED

Theorem genrec_ok_classFieldsOf[local]:
  !fs p ctor ihs i. CL_FueledM_ok (CL_classFieldsOf_FueledM p ctor ihs i fs)
Proof
  Induct_on `fs` >>
  genrec_mono [CL_classFieldsOf_FueledM_def]
QED

Theorem genrec_ok_classMinorSlot[local]:
  CL_FueledM_ok (CL_classMinorSlot_FueledM rd c ctor)
Proof

  genrec_mono [CL_classMinorSlot_FueledM_def]
QED

Theorem genrec_ok_classCtorOf[local]:
  CL_FueledM_ok (CL_classCtorOf_FueledM (CL_fueledOpsM mode) env p ftys rd Ms c ctor)
Proof

  genrec_mono [CL_classCtorOf_FueledM_def, genrec_ok_unwrapOr, genrec_ok_classFieldsAgree, genrec_ok_classFieldsOf, genrec_ok_classMinorSlot]
QED

Theorem genrec_ok_classCtorsOf[local]:
  !cs mode env p ftys rd Ms c. CL_FueledM_ok (CL_classCtorsOf_FueledM (CL_fueledOpsM mode) env p ftys rd Ms c cs)
Proof
  Induct_on `cs` >>
  genrec_mono [CL_classCtorsOf_FueledM_def, genrec_ok_classCtorOf]
QED

Theorem genrec_ok_classesCtors[local]:
  !ls mode env p ftys rd Ms c. CL_FueledM_ok (CL_classesCtors_FueledM (CL_fueledOpsM mode) env p ftys rd Ms c ls)
Proof
  Induct_on `ls` >>
  genrec_mono [CL_classesCtors_FueledM_def, genrec_ok_classCtorsOf]
QED

Theorem genrec_ok_whnfTelescope[local]:
  !n mode env i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct_on `n` >>
  genrec_mono [CL_whnfTelescope_FueledM_def]
QED

Theorem genrec_ok_reducedFormer[local]:
  CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof

  genrec_mono [CL_reducedFormer_FueledM_def, genrec_ok_whnfTelescope]
QED

Theorem genrec_ok_familyTelescope[local]:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof

  genrec_mono [CL_familyTelescope_FueledM_def, genrec_ok_reducedFormer]
QED

Theorem genrec_ok_classFormerTy[local]:
  CL_FueledM_ok (CL_classFormerTy_FueledM (CL_fueledOpsM mode) fe formers M)
Proof

  genrec_mono [CL_classFormerTy_FueledM_def, genrec_ok_familyTelescope]
QED

Theorem genrec_ok_List_mapMLoop[local]:
  !xs f acc. (!a. CL_FueledM_ok (f a)) ==> CL_FueledM_ok (CL_List_mapMLoop_FueledM f xs acc)
Proof
  Induct_on `xs` >>
  genrec_mono [CL_List_mapMLoop_FueledM_def]
QED

Theorem genrec_ok_List_mapM[local]:
  (!a. CL_FueledM_ok (f a)) ==> CL_FueledM_ok (CL_List_mapM_FueledM f xs)
Proof

  genrec_mono [CL_List_mapM_FueledM_def, genrec_ok_List_mapMLoop]
QED

Theorem genrec_ok_classConstOk[local]:
  CL_FueledM_ok (CL_classConstOk_FueledM (CL_fueledOpsM mode) fe cv)
Proof

  genrec_mono [CL_classConstOk_FueledM_def]
QED

Theorem genrec_ok_classRecTyCheck[local]:
  CL_FueledM_ok (CL_classRecTyCheck_FueledM (CL_fueledOpsM mode) fe cvRi cvG)
Proof

  genrec_mono [CL_classRecTyCheck_FueledM_def, genrec_ok_classConstOk]
QED

Theorem genrec_ok_classRecTyOk[local]:
  CL_FueledM_ok (CL_classRecTyOk_FueledM (CL_fueledOpsM mode) fe g k rc cv c)
Proof

  genrec_mono [CL_classRecTyOk_FueledM_def, genrec_ok_unwrapOr, genrec_ok_classRecTyCheck]
QED

Theorem genrec_ok_classRecTysOk[local]:
  !rs mode fe g k cvs cs. CL_FueledM_ok (CL_classRecTysOk_FueledM (CL_fueledOpsM mode) fe g k rs cvs cs)
Proof
  Induct_on `rs` >> Cases_on `cvs` >> Cases_on `cs` >>
  genrec_mono [CL_classRecTysOk_FueledM_def, genrec_ok_classRecTyOk]
QED

Theorem genrec_ok_classRuleCheck[local]:
  CL_FueledM_ok (CL_classRuleCheck_FueledM (CL_fueledOpsM mode) feT feR cvR n gen)
Proof

  genrec_mono [CL_classRuleCheck_FueledM_def, genrec_ok_unwrapOr]
QED

Theorem genrec_ok_classRuleOk[local]:
  CL_FueledM_ok (CL_classRuleOk_FueledM (CL_fueledOpsM mode) feT feR cvR n gen)
Proof

  genrec_mono [CL_classRuleOk_FueledM_def, genrec_ok_classRuleCheck]
QED

Theorem genrec_ok_classRulesOk[local]:
  !xs mode feT feR g recOf cvR c. CL_FueledM_ok (CL_classRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cvR c xs)
Proof
  Induct_on `xs` >>
  genrec_mono [CL_classRulesOk_FueledM_def, genrec_ok_unwrapOr, genrec_ok_classRuleOk]
QED

Theorem genrec_ok_classRecsRulesOk[local]:
  !cvs mode feT feR g recOf cs. CL_FueledM_ok (CL_classRecsRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cvs cs)
Proof
  Induct_on `cvs` >> Cases_on `cs` >>
  genrec_mono [CL_classRecsRulesOk_FueledM_def, genrec_ok_classRulesOk]
QED

Theorem genrec_cached_unfold_rules_ok[local]:
  CL_Cached_classRecsRulesOkC CL_CheckMode_verified (CL_mkFEnv env)
    (CL_Cached_classFeROvl p Ms cvGs cs (CL_mkFEnv env)) g recOf cvGs cs =
  CL_classRecsRulesOk_CheckCM
    (CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs cs env)))
    (CL_mkFEnv env) (CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs cs env)) g recOf cvGs cs
Proof
  `CL_FEnv_ok (CL_Cached_classFeROvl p Ms cvGs cs (CL_mkFEnv env))` by
    simp [CL_Cached_classFeROvl_def, CL_FEnv_ok_overlay] >>
  `(CL_mkFEnv env).ovl = []` by simp [CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  simp [CL_Cached_classRecsRulesOkC_eq, CL_FEnv_ok_mkFEnv,
        CL_Cached_classRecsRulesOk_classFeROvl, CL_Cached_classFeR_mkFEnv]
QED

Theorem genrec_ok_unwrap[local]:
  CL_unwrapOr opn err s = CL_Except_ok (a,s') <=>
  opn = SOME a /\ s' = s
Proof
  Cases_on `opn` >> simp [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >> metis_tac []
QED

val genrec_bind_invert =
  qpat_x_assum `CL_StateT_bind _ _ _ = CL_Except_ok _`
    (strip_assume_tac o SIMP_RULE bool_ss [Once CL_StateT_bind_ok]);
val genrec_guard_invert =
  qpat_x_assum `(if _ then _ else _) _ = CL_Except_ok _` mp_tac >>
  IF_CASES_TAC >>
  simp [CL_StateT_bind_throw, CL_StateT_throw_apply];

(* Put the assumptions of the staged specifications in a single implication. *)
fun genrec_flatten th =
  let val th = SPEC_ALL th in
    if is_imp (concl th) then genrec_flatten (UNDISCH th) else th
  end;
Theorem genrec_rules_stage[local]:
  CL_EnvWF env ==>
  CL_Cached_Runs (CL_classRecTysOk_FueledM (CL_fueledOpsM CL_CheckMode_verified)
      (CL_mkFEnv env) g k p.recs cvRis cls) cvGs ==>
  CL_Cached_CSOKAll CL_CheckMode_verified s ==>
  CL_Triple_CheckCM
    (CL_classRecsRulesOk_CheckCM
      (CL_Cached_sharedOpsRuleR CL_CheckMode_verified
        (CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs cls env)))
      (CL_mkFEnv env) (CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs cls env))
      g recOf cvGs cls)
    (\s0. s0 = s)
    (\v s'. CL_Cached_CSOKAll CL_CheckMode_verified s' /\
      CL_Cached_Runs (CL_classRecsRulesOk_FueledM (CL_fueledOpsM CL_CheckMode_verified)
        (CL_mkFEnv env) (CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs cls env))
        g recOf cvGs cls) v)
Proof
  rpt strip_tac >>
  irule CL_Cached_classRecsRulesOkS_spec >> simp [] >>
  metis_tac [CL_Cached_envWF_ruleEnv]
QED

fun genrec_stage src =
  let val th = genrec_flatten (SIMP_RULE bool_ss [CL_Triple_CheckCM_run] src)
      val run = List.find is_eq (hyp th)
  in
    case run of NONE => NO_TAC
    | SOME r => drule_all (List.foldr (fn (tm,t) => DISCH tm t) th
         (r :: List.filter (fn tm => not (aconv tm r)) (hyp th))) >> strip_tac
  end;

Theorem genrec_stable_of_run[local]:
  CL_Cached_Runs m v ==> CL_FueledM_ok m ==>
  ?n. !f. n <= f ==> m f = CL_Except_ok v
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def] >> metis_tac []
QED

fun genrec_head name tm =
  let val hd = fst (strip_comb tm) in
    is_const hd andalso #Name (dest_thy_const hd) = name
  end;
fun genrec_stabilize ok_ths (asl,w) =
  let val runs = List.filter (genrec_head "CL_Cached_Runs") asl in
    MAP_EVERY (fn tm =>
      mp_tac (MATCH_MP genrec_stable_of_run (ASSUME tm)) >>
      simp ok_ths >> strip_tac) runs (asl,w)
  end;
(* Choose a fuel at least as large as each successful stage requires. *)
fun genrec_common_fuel ths (asl,w) =
  let
    fun bound tm =
      let val (x,c) = dest_forall tm
          val (p,q) = dest_imp c
          val (n,y) = numSyntax.dest_leq p
      in
        if aconv x y andalso
           genrec_head "CL_Except_ok" (rhs q) then (n,ASSUME tm)
        else raise Fail "not a stable run"
      end;
    val bounds = List.mapPartial (fn t => SOME (bound t) handle _ => NONE) asl;
    val fuel = List.foldr (fn ((n,_),m) => numSyntax.mk_max (n,m)) ``0:num`` bounds;
    fun at_fuel (_,th) =
      let val sth = SPEC fuel th
          val le = fst (dest_imp (concl sth))
      in MP sth (EQT_ELIM (SIMP_CONV (srw_ss()) [MAX_LE] le)) end;
  in
    (exists_tac fuel >> simp (map at_fuel bounds @ ths)) (asl,w)
  end;

(* Aux: genRecCheck at FueledM (the instance the statement below runs; copy of the Lean body with FueledM's bind/pure/throw) *)
Definition CL_genRecCheck_FueledM_def:
  (CL_genRecCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> num -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (block:CL_ConstantInfo list) =
    CL_FueledM_bind (CL_targetRecPins_FueledM p block) (\(xr:unit).
    CL_FueledM_bind (CL_classStreamRecs_FueledM ops fe p.recs) (\(cvRis:CL_ConstantVal list).
    let xdo_jp = (\(xr1:unit).
             let xdo_jp = (\(xr2:unit).
                      let formerTys = MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p) in
                      CL_FueledM_bind (CL_classesNfs_FueledM ops fe.env p formerTys tbl Ms) (\(Ms1:CL_TargetMajor list).
                      CL_FueledM_bind (CL_classesCtors_FueledM ops fe.env p formerTys rd Ms1 0 Ms1) (\(ctors:CL_ClassCtor list list).
                      let xdo_jp = (\(xr3:unit).
                               CL_FueledM_bind (CL_List_mapM_FueledM (CL_classFormerTy_FueledM ops fe (CL_BlockShape_formers p))
                                    Ms1) (\(formerTysC:CL_Expr list).
                               let elim = CL_structElimLevel p.elim p.large in
                               let g0 = (<| nP := p.nP ; params := params ; cls := Ms1 ; formerTys := formerTysC ; slots := rd.slots ; ctors := ctors ; elim := elim ; pre := [] |> : CL_ClassGen) in
                               CL_FueledM_bind (CL_unwrapOr_FueledM (CL_ClassGen_prefixBinders g0)
                                    (CL_CheckError_internal (CL_Str "generated recursor: recursor prefix"))) (\(pre:CL_Expr list).
                               let g = (<| nP := g0.nP ; params := g0.params ; cls := g0.cls ; formerTys := g0.formerTys ; slots := g0.slots ; ctors := g0.ctors ; elim := g0.elim ; pre := pre |> : CL_ClassGen) in
                               CL_FueledM_bind (CL_classRecTysOk_FueledM ops fe g (CL_BlockShape_k p) p.recs cvRis rd.recCls) (\(cvGs:CL_ConstantVal list).
                               CL_classRecsRulesOk_FueledM ops fe (CL_classFeR p Ms1 cvGs rd.recCls fe) g
                                 (CL_classRecOf rd.recCls cvGs)
                                 cvGs
                                 rd.recCls)))) in
                      if LENGTH (FILTER CL_ClassSlot_isMinor rd.slots) = SUM (MAP (\x. LENGTH x) ctors) then
                        xdo_jp ()
                      else
                        CL_FueledM_bind (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))) (\(xr3:unit).
                        xdo_jp xr3)))) in
             if p.large /\
                ~CL_blockLargeElimAllowed p (nestedBit \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms) then
               CL_FueledM_bind (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))) (\(xr2:unit).
               xdo_jp xr2)
             else
               xdo_jp ()) in
    if 0 < CL_BlockShape_k p then
      xdo_jp ()
    else
      CL_FueledM_bind (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "generated recursor: the block declares no family"))) (\(xr1:unit).
      xdo_jp xr1)))
End

(* Lean: ConLeche.Cached.genRecCheckS_spec  Verify_Cached_GenRecC.lean:1014 *)
Theorem CL_Cached_genRecCheckS_spec:
  !(env2:CL_Env).
    CL_EnvWF env2 ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list).
       CL_Cached_ListAll (CL_Cached_ClassMajScoped p.nP) Ms0 ==>
       (!(block:CL_ConstantInfo list).
          CL_Cached_ListAll CL_Cached_TyClosed (CL_BlockShape_formers p) ==>
          (!(s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env2 s0 ==>
             CL_Triple_CheckCM
               (CL_Cached_genRecCheckC CL_CheckMode_verified (CL_mkFEnv env2) p nestedBit params tbl rd Ms0
                  block)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (s':CL_Cached_CState).
                  CL_Cached_CSOKF s' /\
                  CL_Cached_Runs
                    (CL_genRecCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env2) p
                       nestedBit
                       params
                       tbl
                       rd
                       Ms0
                       block)
                    v))))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Cached_genRecCheckC _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp [CL_Cached_genRecCheckC_def, LET_THM,
      CL_Cached_classStreamRecsC_eq, CL_Cached_classesNfsC_eq,
      CL_Cached_classesCtorsC_eq, CL_Cached_classFormerTyC_eq,
      CL_Cached_ClassGen_prefixBindersC_eq, CL_Cached_classRecTysOkC_eq,
      genrec_cached_unfold_rules_ok, CL_FEnv_ok_mkFEnv, CL_mkFEnv_env] >> disch_tac >>
  genrec_bind_invert >> genrec_stage CL_Cached_targetRecPinsS_spec >>
  genrec_bind_invert >> genrec_stage CL_Cached_classStreamRecsS_spec >>
  genrec_guard_invert >> disch_tac >> genrec_guard_invert >> disch_tac >>
  imp_res_tac CL_Cached_listAll_targetMajScoped >>
  imp_res_tac CL_Cached_allWS_types >>
  genrec_bind_invert >> genrec_stage CL_Cached_classesNfsS_spec >>
  genrec_bind_invert >> genrec_stage CL_Cached_classesCtorsS_spec >>
  genrec_guard_invert >> disch_tac >>
  genrec_bind_invert >> genrec_stage CL_Cached_classFormerTysS_spec >>
  genrec_bind_invert >>
  gvs [genrec_ok_unwrap] >>
  genrec_bind_invert >> genrec_stage CL_Cached_classRecTysOkS_spec >>
  genrec_bind_invert >> gvs [CL_Cached_flushC_run] >>
  imp_res_tac CL_Cached_csok_residue >> imp_res_tac (Q.SPEC `CL_CheckMode_verified` CL_Cached_CSOKAll_flushed) >>
  genrec_bind_invert >> genrec_stage genrec_rules_stage >>
  genrec_bind_invert >> gvs [CL_Cached_flushC_run, CL_StateT_pure_apply] >>
  (conj_tac >- metis_tac [CL_Cached_CSOKAll_residue, CL_Cached_csokF_flushed]) >>
  genrec_stabilize [genrec_ok_classStreamRecs, genrec_ok_targetRecPins,
    genrec_ok_classesNfs, genrec_ok_classesCtors, genrec_ok_List_mapM,
    genrec_ok_classFormerTy, genrec_ok_classRecTysOk, genrec_ok_classRecsRulesOk] >>
  REWRITE_TAC [CL_Cached_Runs_def] >>
  genrec_common_fuel [CL_genRecCheck_FueledM_def, CL_FueledM_bind_def,
    LET_THM, CL_Except_bind_simps, CL_Cached_classFeR_mkFEnv, CL_mkFEnv_env,
    CL_unwrapOr_FueledM_def, CL_FueledM_pure_def]
QED
