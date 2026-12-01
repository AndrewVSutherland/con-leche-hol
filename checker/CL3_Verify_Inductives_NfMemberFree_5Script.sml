Theory CL3_Verify_Inductives_NfMemberFree_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Basis_Names CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT3_Kernel_Name CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_Level CL_Verify_InferLemmas_1
  CL_Kernel_Name_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLemmas_1 CL3_Kernel_CoreIO_1 CL3_Verify_IotaReduct_1
  CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3 CL3_Verify_Inductives_NfMemberFree_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nf_getD_mem[local]:
  !xs i (z:CL_Expr). i < LENGTH xs ==> MEM (CL_List_getD xs i z) xs
Proof
  rw [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  simp [MEM_EL] >> metis_tac []
QED

Theorem nf_find_mem[local]:
  !xs p (x:CL_RecRule). FIND p xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> Cases_on ‘p h’ >> simp [] >> metis_tac []
QED

Theorem nf_iota[local]:
  !mode env names fuel d.
    CL_WhnfNamesFree env names ==>
    (!x y. CL_whnf mode F env fuel d x = CL_Except_ok y ==>
           ~CL_Expr_occDeep names x ==> ~CL_Expr_occDeep names y) ==>
    (!x y. CL_inferTypeIO mode F env fuel d x = CL_Except_ok y ==>
           ~CL_Expr_occDeep names x ==> ~CL_Expr_occDeep names y) ==>
    !e out. CL_iotaRecFueled mode F env fuel d e = CL_Except_ok (SOME out) ==>
            ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names out
Proof
  rpt gen_tac >> ntac 3 disch_tac >> rpt gen_tac >> ntac 2 disch_tac >> drule CL_iotaRec_inv >> strip_tac >> gvs [] >>
  ‘~MEM c names’ by metis_tac [CL_Expr_not_mem_of_getAppFn] >>
  ‘~CL_Expr_occDeep names major’ by
    (qpat_x_assum ‘CL_prepareMajorFueled _ _ _ _ _ _ _ _ _ = _’
        (mp_tac o MATCH_MP CL_prepareMajorFueled_ind) >>
     disch_then (qspec_then ‘\x. ~CL_Expr_occDeep names x’ mp_tac) >>
     simp [] >> impl_tac >- metis_tac [] >>
     impl_tac >-
       (rpt strip_tac >> drule CL_litMajorToCtorFueled_inv >> strip_tac >>
        metis_tac [CL_litToCtorIfNat_occDeep, CL_strLitToConstructor_occDeep]) >>
     impl_tac >-
       (mp_tac (Q.SPECL [‘mode’,‘env’,‘names’] CL_majorToCtor_occDeep) >>
        simp [] >> disch_then (qspecl_then [‘fuel’,‘d’] mp_tac) >>
        impl_tac >- metis_tac [] >> impl_tac >- metis_tac [] >>
        disch_then (qspecl_then [‘c’,‘cv’,‘mI’,‘rP’,‘isK’,‘rules’] mp_tac) >> simp []) >>
     impl_tac >-
       (‘mI < LENGTH (CL_Expr_getAppArgs e)’ by simp [] >>
        irule (MP_CANON (Q.SPECL [‘names’,‘e’] CL_Expr_occDeep_getAppArgs)) >>
        qexists_tac ‘e’ >> simp [nf_getD_mem]) >>
     simp []) >>
  simp [CL_RecRule_iotaReduct_eq_instSpine] >>
  irule CL_Expr_occDeep_instSpine >> conj_tac
  >- (simp [MEM_APPEND] >> metis_tac [CL_Expr_occDeep_getAppArgs, MEM_TAKE, MEM_DROP_IMP])
  >- (simp [CL_Expr_occDeep_instantiateLevelParams] >> irule CL_Expr_occDeep_lamBody >>
      fs [CL_WhnfNamesFree_def] >> metis_tac [nf_find_mem])
QED

Theorem nf_nat_result[local]:
  !mode env names fuel d e e2.
    CL_WhnfNamesFree env names ==>
    CL_reduceNatFueled mode F env fuel d e = CL_Except_ok (SOME e2) ==>
    ~CL_Expr_occDeep names e2
Proof
  rpt gen_tac >> disch_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_reduceNat_inv_bool) >>
  gvs [CL_Expr_occDeep_def, CL_WhnfNamesFree_def]
QED

Theorem nf_whnf_loop[local]:
  !mode env names fuel.
    CL_WhnfNamesFree env names ==>
    (!c d e e'. CL_whnfCore mode F env fuel d e c = CL_Except_ok e' ==>
        ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names e') ==>
    !n d e e'. CL_whnfLoop_CheckM (CL_pureFns mode F env fuel) env d n e = CL_Except_ok e' ==>
        ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names e'
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> Induct >> simp [CL_whnfLoop_CheckM_def] >>
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_whnfStep_inv) >> disch_tac >>
  ‘~CL_Expr_occDeep names e1’ by metis_tac [] >>
  metis_tac [nf_nat_result, CL_unfoldDefinition_occDeep]
QED

fun nf_apply_run ih run =
  qpat_assum ih (fn h => qpat_assum run (MATCH_MP_TAC o MATCH_MP h));

val nf_core_run = nf_apply_run
  ‘!c d e e'. CL_whnfCore mode F env fuel d e c = CL_Except_ok e' ==> _’;
val nf_loop_run = nf_apply_run
  ‘!d e e'. CL_whnf mode F env fuel d e = CL_Except_ok e' ==> _’;

fun infer_occ_tac fnc succ body forinv laminv appinv letinv projinv =
  let
    val use_inf = nf_apply_run
      ‘!d e t. ^fnc mode F env fuel d e = CL_Except_ok t ==> _’
  in
  rpt gen_tac >> Cases_on ‘e’ >> ntac 2 disch_tac
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_bvar _) = CL_Except_ok t (* a *)’] >-
    gvs [succ, body]
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_sort _) = CL_Except_ok t (* a *)’] >-
    gvs [succ, body, CL_Expr_occDeep_def]
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_fvar _ _) = CL_Except_ok t (* a *)’] >-
    (fs [succ, body] >> BasicProvers.EVERY_CASE_TAC >> gvs [CL_Expr_occDeep_def])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_const _ _) = CL_Except_ok t (* a *)’] >-
    (fs [succ, body, CL_Except_bind_simps] >> BasicProvers.EVERY_CASE_TAC >>
     gvs [CL_Expr_occDeep_def, CL_Expr_occDeep_instantiateLevelParams, CL_WhnfNamesFree_def,
          CL_Except_bind_simps] >> metis_tac [])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_lit (l:CL_Literal)) = CL_Except_ok t (* a *)’] >-
    (Cases_on ‘l’ >> fs [succ, body] >> BasicProvers.EVERY_CASE_TAC >>
     gvs [CL_Expr_occDeep_def, CL_WhnfNamesFree_def] >> metis_tac [])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_forallE _ _) = CL_Except_ok t (* a *)’] >-
    (drule forinv >> strip_tac >> gvs [CL_Expr_occDeep_def])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_lam ty b) = CL_Except_ok t (* a *)’] >-
    (drule laminv >> strip_tac >> gvs [CL_Expr_occDeep_def] >>
     irule CL_Expr_occDeep_abstract1 >>
     use_inf ‘^fnc mode F env fuel (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) = _’ >>
     irule CL_Expr_occDeep_instantiate1 >> simp [CL_Expr_occDeep_def])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_app f a) = CL_Except_ok t (* a *)’] >-
    (drule appinv >> strip_tac >> gvs [CL_Expr_occDeep_def] >>
     ‘~CL_Expr_occDeep names (CL_Expr_forallE ty' body')’ by
       (nf_loop_run ‘CL_whnf mode F env fuel d _ = CL_Except_ok (CL_Expr_forallE ty' body')’ >>
        use_inf ‘^fnc mode F env fuel d f = CL_Except_ok tf’ >> simp []) >>
     fs [CL_Expr_occDeep_def] >> irule CL_Expr_occDeep_instantiate1 >> simp [])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_letE _ v b) = CL_Except_ok t (* a *)’] >-
    (drule letinv >> strip_tac >> fs [CL_Expr_occDeep_def] >>
     use_inf ‘^fnc mode F env fuel d (CL_Expr_instantiate1 b v 0) = CL_Except_ok t’ >>
     irule CL_Expr_occDeep_instantiate1 >> simp [])
  >~ [‘^fnc mode F env (fuel + 1) d (CL_Expr_proj sn i pe) = CL_Except_ok t (* a *)’] >-
    (drule projinv >> strip_tac >> gvs [CL_Expr_occDeep_def] >>
     ‘~CL_Expr_occDeep names te’ by
       (nf_loop_run ‘CL_whnf mode F env fuel d tpe = CL_Except_ok te’ >>
        use_inf ‘^fnc mode F env fuel d pe = CL_Except_ok tpe’ >> simp []) >>
     ‘!a. MEM a (CL_Expr_getAppArgs te) ==> ~CL_Expr_occDeep names a’ by
       (qpat_assum ‘~CL_Expr_occDeep names te’
          (ACCEPT_TAC o MATCH_MP (Q.SPECL [‘names’,‘te’] CL_Expr_occDeep_getAppArgs))) >>
     qpat_assum ‘CL_WhnfNamesFree env names’ (fn h =>
       qpat_assum ‘CL_Env_findProjQ env _ _ = SOME entry’ (fn hf =>
         qpat_assum ‘LENGTH (CL_Expr_getAppArgs te) = (entry:CL_ProjEntry).numParams’ (fn hl =>
           mp_tac (Q.SPEC ‘pe’ (MP (Q.SPECL [‘us’,‘CL_Expr_getAppArgs te’]
             (MATCH_MP (MP (Q.SPECL [‘env’,‘names’] CL_projEntry_typeAt_occDeep) h) hf)) hl))))) >>
     simp [])
  end;

(* Lean: ConLeche.whnfPres_occDeep  Verify_Inductives_NfMemberFree.lean:531 *)
Theorem CL_whnfPres_occDeep:
  !(mode:CL_CheckMode) (env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(fuel:num).
       (!(c:bool) (d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnfCore mode F env fuel d e c = CL_Except_ok e' ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names e') /\
       (!(d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnf mode F env fuel d e = CL_Except_ok e' ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names e') /\
       (!(d:num) (e:CL_Expr) (t:CL_Expr).
          CL_inferTypeCore mode F env fuel d e = CL_Except_ok t ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names t) /\
       (!(d:num) (e:CL_Expr) (t:CL_Expr).
          CL_inferTypeCoreIO mode F env fuel d e = CL_Except_ok t ==>
          ~CL_Expr_occDeep names e ==>
          ~CL_Expr_occDeep names t))
Proof
  rpt gen_tac >> disch_tac >> Induct_on ‘fuel’
  >- simp [CL_whnfCore_zero, CL_whnf_zero, CL_inferTypeCore_zero, CL_inferTypeCoreIO_zero] >>
  pop_assum strip_assume_tac >>
  ‘!d e t. CL_inferTypeIO mode F env fuel d e = CL_Except_ok t ==>
           ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names t’
    by (qpat_assum ‘!d e t. CL_inferTypeCoreIO mode F env fuel d e = CL_Except_ok t ==> _’
         (ACCEPT_TAC o MP (Q.SPECL [‘mode’,‘env’,‘names’,‘fuel’] CL_inferTypeIO_occDeep_of))) >>
  PURE_REWRITE_TAC [ADD1] >> rpt conj_tac
  >- (rpt gen_tac >> Cases_on ‘e’ >> ntac 2 disch_tac >>
      TRY (gvs [CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def] >> NO_TAC)
      >~ [‘CL_whnfCore _ F _ (_ + 1) _ (CL_Expr_letE _ _ _) _ = _ (* a *)’] >-
       (drule CL_whnfCore_letE_inv >> strip_tac >> fs [CL_Expr_occDeep_def] >>
        nf_core_run ‘CL_whnfCore mode F env fuel d (CL_Expr_instantiate1 _ _ 0) c = CL_Except_ok e'’ >>
        irule CL_Expr_occDeep_instantiate1 >> simp [])
      >~ [‘CL_whnfCore _ F _ (_ + 1) _ (CL_Expr_app f a) _ = _ (* a *)’] >-
       (drule CL_whnf_app_inv >> strip_tac >> gvs [CL_Expr_occDeep_def]
        >~ [‘CL_whnfCore mode F env fuel d f c = CL_Except_ok (CL_Expr_lam ty b) (* a *)’] >-
          (‘~CL_Expr_occDeep names (CL_Expr_lam ty b)’ by
             (nf_core_run ‘CL_whnfCore mode F env fuel d f c = CL_Except_ok (CL_Expr_lam ty b)’ >> simp []) >>
           fs [CL_Expr_occDeep_def] >>
           nf_core_run ‘CL_whnfCore mode F env fuel d (CL_Expr_instantiate1 b a 0) c = CL_Except_ok e'’ >>
           irule CL_Expr_occDeep_instantiate1 >> simp [])
        >~ [‘CL_iotaRecFueled mode F env fuel d (CL_Expr_app f' a) = CL_Except_ok (SOME r) (* a *)’] >-
          (nf_core_run ‘CL_whnfCore mode F env fuel d r c = CL_Except_ok e'’ >>
           ‘~CL_Expr_occDeep names (CL_Expr_app f' a)’ by
              (simp [CL_Expr_occDeep_def] >>
               nf_core_run ‘CL_whnfCore mode F env fuel d f c = CL_Except_ok f'’ >> simp []) >>
           qpat_assum ‘CL_WhnfNamesFree env names’ (fn hn =>
             mp_tac (MP (Q.SPECL [‘mode’,‘env’,‘names’,‘fuel’,‘d’] nf_iota) hn)) >>
           impl_tac >- metis_tac [] >> impl_tac >- metis_tac [] >>
           disch_then (qspecl_then [‘CL_Expr_app f' a’,‘r’] mp_tac) >> simp [])
        >- (nf_core_run ‘CL_whnfCore mode F env fuel d f c = CL_Except_ok _’ >> simp []))
      >~ [‘CL_whnfCore _ F _ (_ + 1) _ (CL_Expr_proj sn i pe) _ = _ (* a *)’] >-
       (drule CL_whnf_proj_inv >> strip_tac >> gvs [CL_Expr_occDeep_def] >>
        ‘~CL_Expr_occDeep names e2’ by metis_tac [] >>
        nf_core_run ‘CL_whnfCore mode F env fuel d m _ = CL_Except_ok e'’ >>
        mp_tac (Q.SPECL [‘mode’,‘F’,‘env’,‘fuel’,‘d’,‘sn’,‘i’,‘e2’,‘m’,
                         ‘\x. ~CL_Expr_occDeep names x’] CL_reduceProjCore_pres) >>
        simp [] >> metis_tac [CL_Expr_occDeep_getAppArgs, CL_strLitToConstructor_occDeep]))
  >- (qpat_assum ‘CL_WhnfNamesFree env names’ (fn hn =>
        qpat_assum ‘!c d e e'. CL_whnfCore mode F env fuel d e c = CL_Except_ok e' ==> _’
          (mp_tac o Q.SPEC ‘CL_whnfLoopFuel’ o MP (MP (Q.SPECL [‘mode’,‘env’,‘names’,‘fuel’] nf_whnf_loop) hn))) >>
      simp [CL_whnf_succ, CL_whnfBody_CheckM_def])
  >- (infer_occ_tac “CL_inferTypeCore” CL_inferTypeCore_succ CL_inferBody_CheckM_def
        CL_inferTypeCore_forall_inv CL_inferTypeCore_lam_inv
        CL_inferTypeCore_app_inv CL_inferTypeCore_letE_inv CL_inferTypeCore_proj_inv)
  >- (infer_occ_tac “CL_inferTypeCoreIO” CL_inferTypeCoreIO_succ CL_inferBodyIO_CheckM_def
        CL_inferTypeCoreIO_forall_inv CL_inferTypeCoreIO_lam_inv
        CL_inferTypeCoreIO_app_inv CL_inferTypeCoreIO_letE_inv CL_inferTypeCoreIO_proj_inv)
QED
