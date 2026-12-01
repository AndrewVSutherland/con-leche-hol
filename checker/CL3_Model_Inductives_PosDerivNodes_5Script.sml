Theory CL3_Model_Inductives_PosDerivNodes_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT_Term_Syntax CLT3_Kernel_Name CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CL_Verify_Denote_Lemmas_1 CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Term_Subst CLT_Semantics_Sat
  CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Verify_Shift_2
  CLT3_Kernel_ExprOps CLT_Model_Rules_Motive CL_Semantics_Frame_1 CLT3_Kernel_CheckerBase CLT_Verify_Shift
  CLT_Model_Currency CLT_Kernel_CoreDefs CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Verify_InferLeaves
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Model_CtxOkP_1 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Model_Rules_Motive_1 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_TypeStep_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem posnodes_pi_frame:
  CL_Model_Rules_Frame dep (CL_Expr_forallE a b) ==>
  CL_Model_Rules_Frame dep a /\
  CL_Model_Rules_Frame (dep + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  strip_tac >>
  `CL_Expr_LeavesBounded a /\ CL_Expr_LeavesBounded b` by
    fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  metis_tac [CL_Semantics_frame_open2]
QED

Theorem posnodes_pi_read:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_CtxOkP L env m phi dep Delta (CL_Expr_forallE a b) /\
  CL_Verify_denote m env phi dep (CL_Expr_forallE a b) = SOME ea /\
  CL_Model_Rules_GradedTy L Delta ea ==>
  ?ta ba. CL_Model_CtxOkP L env m phi dep Delta a /\
    CL_Verify_denote m env phi dep a = SOME ta /\ CL_Model_Rules_GradedTy L Delta ta /\
    CL_Model_CtxOkP L env m phi (dep + 1) (ta::Delta)
      (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) /\
    CL_Verify_denote m env phi (dep + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) = SOME ba /\
    CL_Model_Rules_GradedTy L (ta::Delta) ba
Proof
  strip_tac >> drule_then strip_assume_tac CL_Verify_denote_forallE_inv >>
  qpat_x_assum `ea = _` SUBST_ALL_TAC >> fs [CL_Model_Rules_GradedTy_def] >>
  `!rho. CL_Semantics_Sat L Delta rho ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi ta ba)` by
    metis_tac [CL_Model_WellDenotedTy_def] >>
  drule_all_then strip_assume_tac CL_Semantics_WellDenoted_hoist_piTy' >>
  simp [] >>
  `CL_Model_CtxOkP L env m phi dep Delta a` by
    metis_tac [CL_Model_CtxOkP_forallE_ty] >>
  `CL_Model_CtxOkP L env m phi dep Delta b` by
    metis_tac [CL_Model_CtxOkP_forallE_body] >>
  simp [] >> irule CL_Model_CtxOkP_openS >> simp []
QED

Theorem posnodes_drop_cons:
  h <= d /\ DROP (d - h) Delta = D ==> DROP (d + 1 - h) (a::Delta) = D
Proof
  strip_tac >> `d + 1 - h = SUC (d - h)` by decide_tac >> simp [DROP_def]
QED

Theorem posnodes_params_read:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ h <= d /\
  CL_Model_Rules_Frame d w /\ CL_Model_CtxOkP L env m phi d Delta w /\
  CL_Verify_denote m env phi d w = SOME wa /\
  (!x. MEM x (TAKE n (CL_Expr_getAppArgs w)) ==> CL_Expr_WScoped h x) ==>
  (?dsa. CL_Verify_DenoteSpine m env phi h (TAKE n (CL_Expr_getAppArgs w)) dsa) /\
  (!x. MEM x (TAKE n (CL_Expr_getAppArgs w)) ==>
       CL_Model_CtxOkP L env m phi h (DROP (d - h) Delta) x /\ CL_Expr_LeavesBounded x)
Proof
  strip_tac >>
  `!x l. MEM x (TAKE n (CL_Expr_getAppArgs w)) /\ MEM l (CL_Expr_fvarLeaves x) ==>
         MEM l (CL_Expr_fvarLeaves w)` by
    (rpt strip_tac >>
     `MEM x (CL_Expr_getAppArgs w)` by metis_tac [MEM_TAKE] >>
     ONCE_REWRITE_TAC [GSYM CL_Expr_mkAppN_getApp] >>
     metis_tac [CL_Model_leaves_mkAppN_arg]) >>
  conj_tac
  >- (`CL_Verify_denote m env phi d (CL_Expr_mkAppN (CL_Expr_getAppFn w) (CL_Expr_getAppArgs w)) = SOME wa` by
        simp [CL_Expr_mkAppN_getApp] >>
      drule_then strip_assume_tac CL_Verify_denote_mkAppN_inv >>
      drule_then (qspec_then `n` assume_tac) CL_Verify_DenoteSpine_take >>
      metis_tac [CL_Model_DenoteSpine_unlift]) >>
  rpt strip_tac
  >- (irule CL_Model_CtxOkP_drop >> simp [] >> qexists_tac `w` >> simp [] >>
      metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped]) >>
  fs [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >> metis_tac []
QED

val envmodel_pair =
  `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` by simp [];
val get_whnf = envmodel_pair >> drule_all_then strip_assume_tac CL_Model_whnf_facts;
val get_pi_read =
  drule_all_then strip_assume_tac (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] posnodes_pi_read);
fun cont_read hh =
  let val h = `(` @ hh @ `)` in
  (`!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
       CL_Expr_WScoped ` @ h @ ` x /\ CL_Expr_looseBVarsBounded 0 x`) by
    metis_tac [CL_Expr_bvarB_le, LESS_EQ_REFL] >>
  (`(?dsa. CL_Verify_DenoteSpine (FST mp) env phi ` @ h @ ` (TAKE nPc (CL_Expr_getAppArgs w)) dsa) /\
   (!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
        CL_Model_CtxOkP L env (FST mp) phi ` @ h @ ` (DROP (dep - ` @ h @ `) Deltaa) x /\
        CL_Expr_LeavesBounded x)`) by
    (irule posnodes_params_read >> simp [] >> metis_tac []) >>
  pop_assum strip_assume_tac end;
fun use_read_ih pat Delta t =
  qpat_x_assum pat mp_tac >>
  impl_tac >- (first_assum ACCEPT_TAC ORELSE decide_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [Delta,t] mp_tac) >> simp [];
fun finish_node prog ds =
  irule CL_Model_NodesSem_cons_node >> simp [CL_Model_NodesSem_nil] >> conj_tac
  >- (simp [CL_Model_NodeSemAt_def, CL_PosTree_anc_def, CL_PosTree_key_def, CL_Model_stackCtx_nil] >>
      metis_tac []) >>
  envmodel_pair >> irule CL_Model_frameNodes_of >> simp [CL_Model_stackCtx_nil] >>
  qexistsl_tac [`FF`,ds,`dsa`,`grp`,prog,`us`] >> simp [CL_Model_stackCtx_nil] >> metis_tac [];
(* Lean: ConLeche.Model.posD_nodeSem  Model_Inductives_PosDerivNodes.lean:377 *)
Theorem CL_Model_posD_nodeSem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(FF:num) (Delta0:CL_Term_Term list).
             LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 ==>
             (!(j:CL_PosJ) (ts:CL_PosTree list).
                CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx j ts ==>
                CL_Model_NodeJ L env mp phi ctx FF Delta0 j ts))))
Proof
  rpt gen_tac >> rpt strip_tac >>
  pop_assum mp_tac >> MAP_EVERY qid_spec_tac [`ts`,`j`] >>
  ho_match_mp_tac CL_PosD_strongind >>
  rpt conj_tac >> TRY (simp [CL_Model_NodeJ_def, CL_Model_NodesSem_nil] >> NO_TAC)
  >- (fs [CL_Model_NodeJ_def] >> rpt strip_tac >> get_whnf >>
      drule_then strip_assume_tac posnodes_pi_frame >> get_pi_read >>
      `CL_NestCtx_hiAt ctx (LENGTH prog) <= dep + 1` by decide_tac >>
      `DROP (dep + 1 - CL_NestCtx_hiAt ctx (LENGTH prog)) (ta::Deltaa) =
       CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0` by
        metis_tac [posnodes_drop_cons] >>
      use_read_ih `CL_NestCtx_hiAt ctx (LENGTH prog) <= dep + 1 ==> _` `ta::Deltaa` `ba`)
  >- (fs [CL_Model_NodeJ_def] >> rpt strip_tac >> get_whnf >>
      cont_read `CL_NestCtx_hiAt ctx (LENGTH prog)` >> gvs [] >>
      finish_node `prog` `TAKE nPc (CL_Expr_getAppArgs w)`)
  >- (fs [CL_Model_NodeJ_def] >> rpt strip_tac >> get_whnf >>
      `CL_NestCtx_hiAt ctx 0 <= dep` by (fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
      cont_read `CL_NestCtx_hiAt ctx 0` >>
      `DROP (dep - CL_NestCtx_hiAt ctx 0) Deltaa = Delta0` by
        metis_tac [CL_Model_drop_stack] >>
      fs [CL_Model_stackCtx_nil] >>
      finish_node `[]` `TAKE nPc (CL_Expr_getAppArgs w)`)
  >- (rpt strip_tac >> simp [CL_Model_NodeJ_def] >> envmodel_pair >>
      irule CL_Model_frame_nodes >> simp [] >> qexists_tac `FF` >> gvs [])
  >- (fs [CL_Model_NodeJ_def, CL_fueledOps_def] >> rpt strip_tac >> gvs [] >>
      irule CL_Model_NodesSem_append >> simp [] >> conj_tac
      >- (qpat_x_assum `!x crest. Q x ==> _` (qspecl_then [`(cv,nF)`,`crest`] mp_tac) >>
          impl_tac >- metis_tac [] >> impl_tac >- simp [] >>
          impl_tac >- (qexistsl_tac [`ty`,`sv`] >> simp []) >> strip_tac >>
          qpat_x_assum `CL_Model_Rules_Frame _ crest ==> _` mp_tac >>
          impl_tac >- (first_assum ACCEPT_TAC) >>
          disch_then (qspec_then `ca` mp_tac) >> simp []) >>
      qpat_x_assum `!Q. _ ==> _ ==> CL_Model_NodesSem _ _ _ _ _ _ ts'`
        (qspec_then `Q` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- (rpt strip_tac >> qpat_x_assum `!p. _ \/ _ ==> Q p` (qspec_then `x` mp_tac) >> simp []) >>
      simp [])
  >- (fs [CL_Model_NodeJ_def] >> rpt strip_tac >>
      drule_then strip_assume_tac posnodes_pi_frame >> get_pi_read >>
      irule CL_Model_NodesSem_append >> simp [] >> conj_tac
      >- (use_read_ih `CL_NestCtx_hiAt ctx (LENGTH prog) <= base + j ==> _` `Deltaa` `ta`) >>
      `DROP (base + j + 1 - CL_NestCtx_hiAt ctx (LENGTH prog)) (ta::Deltaa) =
       CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0` by metis_tac [posnodes_drop_cons] >>
      qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH prog) <= base + (j + 1) ==> _`
        (mp_tac o PURE_REWRITE_RULE [ADD_ASSOC]) >>
      impl_tac >- decide_tac >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`ta::Deltaa`,`ba`] mp_tac) >> simp [])
  >- (fs [CL_Model_NodeJ_def] >> rpt strip_tac >>
      `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x /\
                          CL_Expr_looseBVarsBounded 0 x` by metis_tac [CL_Expr_bvarB_le, LESS_EQ_REFL] >>
      `?dsa. CL_Verify_DenoteSpine (FST mp) env phi (CL_NestCtx_hiAt ctx 0) ds dsa` by
        (qpat_x_assum `CL_PosD _ _ _ (CL_PosJ_frame _ _ _ _) _` mp_tac >>
         simp [Once CL_PosD_cases] >> rpt strip_tac >> gvs [] >>
         `MEM (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) grp` by
           metis_tac [CL_headD_mem_of_ne_nil] >>
         irule (SIMP_RULE (srw_ss()) [] CL_Model_familyKey_reads) >> simp [] >>
         metis_tac []) >>
      pop_assum strip_assume_tac >>
      fs [CL_Model_stackCtx_nil] >> finish_node `[]` `ds`)
QED
