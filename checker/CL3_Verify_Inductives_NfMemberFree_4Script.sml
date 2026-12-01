Theory CL3_Verify_Inductives_NfMemberFree_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Kernel_Env CL_Kernel_CoreDefs_1 CL_Verify_InferLemmas_1
  CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_CoreIO_1
  CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.unfoldDefinition_occDeep  Verify_Inductives_NfMemberFree.lean:419 *)
Theorem CL_unfoldDefinition_occDeep:
  !(env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(e:CL_Expr) (e2:CL_Expr).
       CL_unfoldDefinition env e = SOME e2 ==> ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names e2)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_unfoldDefinition_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs [] >> pop_assum mp_tac >> simp [] >>
  irule CL_Expr_occDeep_mkAppN >>
  simp [CL_Expr_occDeep_instantiateLevelParams] >>
  fs [CL_WhnfNamesFree_def] >>
  metis_tac [CL_Expr_not_mem_of_getAppFn, CL_Expr_occDeep_getAppArgs]
QED

(* Lean: ConLeche.etaFabArgsE_occDeep  Verify_Inductives_NfMemberFree.lean:454 *)
Theorem CL_etaFabArgsE_occDeep:
  !(names:CL_Name list) (TT:CL_Name) (targs:CL_Expr list) (major:CL_Expr) (nF:num).
    (!(x:CL_Expr). MEM x targs ==> ~CL_Expr_occDeep names x) ==>
    ~CL_Expr_occDeep names major ==>
    (!(x:CL_Expr). MEM x (CL_etaFabArgsE TT targs major nF) ==> ~CL_Expr_occDeep names x)
Proof
  rw [CL_etaFabArgsE_def, CL_etaProjs_def, MEM_APPEND, MEM_MAP] >>
  gvs [CL_Expr_occDeep_def] >> metis_tac []
QED

(* Lean: ConLeche.majorToCtor_occDeep  Verify_Inductives_NfMemberFree.lean:469 *)
Theorem CL_majorToCtor_occDeep:
  !(mode:CL_CheckMode) (env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(fuel:num) (d:num).
       (!(e:CL_Expr) (w:CL_Expr).
          CL_whnf mode F env fuel d e = CL_Except_ok w ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names w) ==>
       (!(e:CL_Expr) (t:CL_Expr).
          CL_inferTypeIO mode F env fuel d e = CL_Except_ok t ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names t) ==>
       (!(recName:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          ~MEM recName names ==>
          (!(major:CL_Expr) (major':CL_Expr).
             CL_majorToCtorFueled mode F env fuel d recName isK rules major = CL_Except_ok major' ==>
             ~CL_Expr_occDeep names major ==>
             ~CL_Expr_occDeep names major')))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  fs [CL_WhnfNamesFree_def] >>
  drule_then strip_assume_tac CL_majorToCtor_inv
  >- gvs [] >>
  `~MEM (rl:CL_RecRule).ctor names` by
    (qpat_x_assum `!c cv nP nF iT. _ = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT) ==> _`
       (qspecl_then [`(rl:CL_RecRule).ctor`, `cvj`, `cnP`, `cnF`, `TT`] mp_tac) >> simp []) >>
  `~CL_Expr_occDeep names tmaj0` by
    (qpat_x_assum `!e t. CL_inferTypeIO _ _ _ _ _ e = _ ==> _`
       (qspecl_then [`major`, `tmaj0`] mp_tac) >> simp []) >>
  `~CL_Expr_occDeep names tmaj` by
    (qpat_x_assum `!e w. CL_whnf _ _ _ _ _ e = _ ==> _`
       (qspecl_then [`tmaj0`, `tmaj`] mp_tac) >> simp []) >>
  qpat_x_assum `~CL_Expr_occDeep names tmaj`
    (assume_tac o MATCH_MP CL_Expr_occDeep_getAppArgs) >>
  TRY (drule_then strip_assume_tac CL_etaRescueTableQ_inv) >>
  gvs [] >> irule CL_Expr_occDeep_mkAppN >>
  simp [CL_Expr_occDeep_def, MEM_APPEND] >|
  [rpt gen_tac >> disch_tac >>
   qpat_x_assum `!x. MEM x (CL_Expr_getAppArgs tmaj) ==> _` irule >>
   drule_then ACCEPT_TAC rich_listTheory.MEM_TAKE,
   qspecl_then [`names`, `TT`, `CL_Expr_getAppArgs tmaj`, `major`, `tbl.numFields`]
     mp_tac CL_etaFabArgsE_occDeep >> simp [],
   rpt gen_tac >> strip_tac >> gvs [CL_Expr_occDeep_def] >>
   qpat_x_assum `!x. MEM x (CL_Expr_getAppArgs tmaj) ==> _` irule >> simp []]
QED

(* Lean: ConLeche.projEntry_typeAt_occDeep  Verify_Inductives_NfMemberFree.lean:504 *)
Theorem CL_projEntry_typeAt_occDeep:
  !(env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME entry ==>
       (!(us:CL_Level list) (targs:CL_Expr list).
          LENGTH targs = entry.numParams ==>
          (!(pe:CL_Expr).
             (!(a:CL_Expr). MEM a targs ==> ~CL_Expr_occDeep names a) ==>
             ~CL_Expr_occDeep names pe ==>
             ~CL_Expr_occDeep names (CL_ProjEntry_typeAt entry us targs pe))))
Proof
  rw [CL_ProjEntry_typeAt_eq_instSpine] >>
  irule CL_Expr_occDeep_instSpine >>
  fs [CL_Expr_occDeep_instantiateLevelParams, CL_WhnfNamesFree_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.inferTypeIO_occDeep_of  Verify_Inductives_NfMemberFree.lean:521 *)
Theorem CL_inferTypeIO_occDeep_of:
  !(mode:CL_CheckMode) (env:CL_Env) (names:CL_Name list) (fuel:num).
    (!(d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeCoreIO mode F env fuel d e = CL_Except_ok t ==>
       ~CL_Expr_occDeep names e ==>
       ~CL_Expr_occDeep names t) ==>
    (!(d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeIO mode F env fuel d e = CL_Except_ok t ==>
       ~CL_Expr_occDeep names e ==>
       ~CL_Expr_occDeep names t)
Proof
  metis_tac [CL_inferTypeIO_on]
QED
