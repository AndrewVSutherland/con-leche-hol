Theory CL3_Verify_InferLeaves_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CL_Verify_InferLeaves_1
  CLT_Kernel_CoreDefs CL_Verify_Leaves_1 CL_Verify_StrLitExpr_1 CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT_Kernel_Level CL_Verify_InferLemmas_1
  CL_Verify_EnvWF_1 CLT3_Kernel_Core CL_Kernel_Expr_2 CLT_Verify_EnvWF CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_IotaReduct_1
  CL3_Verify_InferLeaves_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem inferLeaves_find_mem[local]:
  !xs P x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

Theorem inferLeaves_rule_rhs[local]:
  CL_EnvWF env /\
  CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  FIND P rules = SOME r ==> ~CL_Expr_hasFvar r.rhs
Proof
  strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >>
  drule inferLeaves_find_mem >> strip_tac >>
  fs [CL_EnvWF_def] >>
  qpat_x_assum `!ci. MEM ci env.consts ==> CL_ConstWF env ci`
    (drule_then (mp_tac o REWRITE_RULE [CL_ConstWF_def])) >>
  simp [] >> metis_tac []
QED

Theorem inferLeaves_prepare[local]:
  CL_prepareMajorFueled mode eager env fuel d c isK rules a = CL_Except_ok m /\
  (!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
    !l. MEM l (CL_Expr_fvarLeaves y) ==> MEM l (CL_Expr_fvarLeaves x)) ==>
  !l. MEM l (CL_Expr_fvarLeaves m) ==> MEM l (CL_Expr_fvarLeaves a)
Proof
  strip_tac >> gen_tac >>
  drule_then
    (mp_tac o Q.SPEC `\x. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves a)`)
    CL_prepareMajorFueled_ind >>
  simp [] >> impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> drule CL_litMajorToCtorFueled_inv >>
          strip_tac >> gvs []
          >- metis_tac [CL_litToCtorIfNat_fvarLeaves] >>
          qpat_x_assum `!x y. CL_whnf _ _ _ _ _ x = CL_Except_ok y ==> _`
            (drule_then (qspec_then `l` mp_tac)) >>
          simp [CL_strLitToConstructor_fvarLeaves])
      >- (rpt strip_tac >> drule CL_majorToCtor_inv >>
          strip_tac >> gvs [EVERY_MEM] >> metis_tac [])) >>
  simp []
QED

Theorem inferLeaves_iota[local]:
  CL_EnvWF env /\ CL_iotaRecFueled mode eager env fuel d e = CL_Except_ok (SOME er) /\
  (!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
    !l. MEM l (CL_Expr_fvarLeaves y) ==> MEM l (CL_Expr_fvarLeaves x)) ==>
  !l. MEM l (CL_Expr_fvarLeaves er) ==> MEM l (CL_Expr_fvarLeaves e)
Proof
  strip_tac >> drule CL_iotaRec_inv >> strip_tac >> gvs [] >>
  `~CL_Expr_hasFvar r.rhs` by metis_tac [inferLeaves_rule_rhs] >>
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) CL_RecRule_fvarLeaves_iotaReduct >>
  qpat_x_assum `MEM _ (_ ++ _)` mp_tac >> simp [MEM_APPEND] >> strip_tac >-
    metis_tac [MEM_TAKE, CL_fvarLeaves_getAppArgs] >>
  `MEM l (CL_Expr_fvarLeaves major)` by metis_tac [MEM_DROP_IMP, CL_fvarLeaves_getAppArgs] >>
  drule_all_then assume_tac inferLeaves_prepare >>
  `MEM (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)) (CL_Expr_getAppArgs e)` by
    simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM] >>
  metis_tac [CL_fvarLeaves_getAppArgs]
QED

Theorem inferLeaves_reduceProj[local]:
  CL_reduceProjCoreFueled mode eager env fuel d sn i c = CL_Except_ok (SOME m) /\
  (!x y. CL_whnf mode eager env fuel d x = CL_Except_ok y ==>
    !l. MEM l (CL_Expr_fvarLeaves y) ==> MEM l (CL_Expr_fvarLeaves x)) ==>
  !l. MEM l (CL_Expr_fvarLeaves m) ==> MEM l (CL_Expr_fvarLeaves c)
Proof
  strip_tac >> gen_tac >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`, `fuel`, `d`, `sn`, `i`, `c`, `m`,
    `\x. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves c)`]
      CL_reduceProjCore_pres) >>
  simp [CL_strLitToConstructor_fvarLeaves] >>
  metis_tac [CL_fvarLeaves_getAppArgs]
QED

Theorem inferLeaves_loop[local]:
  CL_EnvWF env ==>
  (!d x y. CL_whnfCore mode eager env fuel d x F = CL_Except_ok y ==>
    !l. MEM l (CL_Expr_fvarLeaves y) ==> MEM l (CL_Expr_fvarLeaves x)) ==>
  !n d e e'. CL_whnfLoop_CheckM (CL_pureFns mode eager env fuel) env d n e = CL_Except_ok e' ==>
    !l. MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)
Proof
  rpt disch_tac >> Induct >> simp [CL_whnfLoop_CheckM_def] >>
  rpt gen_tac >> disch_tac >> drule CL_whnfStep_inv >> strip_tac >>
  rpt strip_tac >> gvs []
  >- (drule CL_reduceNat_inv >> strip_tac >> fs [CL_Expr_fvarLeaves_def])
  >- (`MEM l (CL_Expr_fvarLeaves e2)` by metis_tac [] >>
      drule CL_reduceNat_inv >> strip_tac >> fs [CL_Expr_fvarLeaves_def])
  >- (imp_res_tac CL_unfoldDefinition_fvarLeaves >> metis_tac [])
  >- metis_tac []
QED

(* Lean: ConLeche.whnfPres_fvarLeaves  Verify_InferLeaves.lean:361 *)
Theorem CL_whnfPres_fvarLeaves:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num).
       (!(c:bool) (d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnfCore mode eager env fuel d e c = CL_Except_ok e' ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e))) /\
       (!(d:num) (e:CL_Expr) (e':CL_Expr).
          CL_whnf mode eager env fuel d e = CL_Except_ok e' ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e))))
Proof
  rpt gen_tac >> disch_tac >> Induct >- simp [CL_whnfCore_zero, CL_whnf_zero] >>
  once_rewrite_tac [ADD1] >> qpat_x_assum `_ /\ _` strip_assume_tac >> conj_tac
  >- (rpt gen_tac >> Cases_on `e` >>
      TRY (simp [CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def] >> NO_TAC)
      >~ [`CL_Expr_letE`] >-
        (rename1 `CL_Expr_letE ty v body` >>
         disch_tac >> drule_then assume_tac CL_whnfCore_letE_inv >>
         rpt strip_tac >>
         `MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body v 0))` by metis_tac [] >>
         drule CL_Expr_fvarLeaves_instantiate1 >>
         simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac [])
      >~ [`CL_Expr_app`] >-
        (rename1 `CL_Expr_app f a` >>
         disch_tac >> drule CL_whnf_app_inv >> strip_tac >>
         rpt strip_tac >> gvs [CL_Expr_fvarLeaves_def, MEM_APPEND]
         >- (`MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body a 0))` by metis_tac [] >>
             drule CL_Expr_fvarLeaves_instantiate1 >> strip_tac
             >- (`MEM l (CL_Expr_fvarLeaves (CL_Expr_lam ty body))` by
                   simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []) >>
             metis_tac [])
         >- (`MEM l (CL_Expr_fvarLeaves e'')` by metis_tac [] >>
             qpat_x_assum `!d e e'. CL_whnf _ _ _ _ d e = _ ==> _`
               (qspec_then `d` assume_tac) >>
             drule_all inferLeaves_iota >>
             simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac [])
         >- metis_tac [])
      >~ [`CL_Expr_proj`] >-
        (disch_tac >> drule CL_whnf_proj_inv >> strip_tac >>
         rpt strip_tac >> gvs [CL_Expr_fvarLeaves_def] >>
         `MEM l (CL_Expr_fvarLeaves m)` by metis_tac [] >>
         qpat_x_assum `!d e e'. CL_whnf _ _ _ _ d e = _ ==> _`
           (qspec_then `d` assume_tac) >>
         drule_all inferLeaves_reduceProj >> metis_tac []))
  >- (simp [CL_whnf_succ, CL_whnfBody_CheckM_def] >>
      `!d x y. CL_whnfCore mode eager env fuel d x F = CL_Except_ok y ==>
        !l. MEM l (CL_Expr_fvarLeaves y) ==> MEM l (CL_Expr_fvarLeaves x)` by metis_tac [] >>
      rpt strip_tac >> drule_all_then ACCEPT_TAC inferLeaves_loop)
QED
