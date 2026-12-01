Theory CL3_Model_Inductives_PosDerivMono_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT_Model_Rules_Inputs CLT_Term_Syntax CLT3_Kernel_Name
  CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity CL_Verify_Denote_Lemmas_1 CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Kernel_ExprOps CL_Verify_Denote_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_Basis_Names CL_Semantics_Sat_1 CLT_Kernel_Level CLT_Semantics_Sat CL_Verify_InferLemmas_1
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Model_Rules_IotaSoundKit_1 CLT3_Kernel_ExprOps
  CLT_Model_Rules_Motive CL_Semantics_Frame_1 CLT3_Kernel_CheckerBase CLT_Verify_Level CLT_Verify_Shift
  CLT_Model_Currency CLT_Kernel_CoreDefs CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CLT_Verify_InferLeaves CL3_Model_CtxOkP_1 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Model_Rules_Motive_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Inductives_PosNodes_1
  CL3_Model_Inductives_TypeStep_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_PosDerivMono_1
  CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4
  CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7
  CL3_Model_Inductives_PosDerivMono_8 CL3_Model_Inductives_PosDerivMono_9
  CLT3_Prelude CL_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun strip_premise th =
  let val p = fst (dest_imp (concl th)) in
    MP th (LIST_CONJ (map ASSUME (strip_conj p)))
  end;

fun hr_proj i =
  let val rule = iffLR (SPEC_ALL CL_Model_HoleRel_def)
  in DISCH (fst (dest_imp (concl rule)))
       (List.nth (CONJUNCTS (UNDISCH rule), i)) end;
val hr_dom = hr_proj 0;
val hr_agree = hr_proj 1;
val hr_member = hr_proj 2;
val hr_frame = hr_proj 3;

(* Specialize the reduction lemma to the model, relation and denotation of
   the current field. Its remaining premise is monotonicity of the WHNF. *)
fun mono_whnf (asl,g) =
  let
    fun find q = valOf (List.find (can (match_term q)) asl);
    val hw = find ``(CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok w``;
    val ([ops,env,dep,e],w) = (snd (strip_comb (lhs hw)), rand (rhs hw));
    val FF = rand ops;
    val [L,R,ea] = snd (strip_comb g);
    val [_,_,m,phi] = snd (strip_comb
      (find ``CL_Model_Rules_RulesInputs L env m phi``));
    val mp = rand m;
    val Delta = List.nth (snd (strip_comb
      (find ``CL_Model_HoleRel L env m phi ctx prog d Delta R``)),7);
    val th = strip_premise (SPEC L CL_Model_mono_of_whnf);
    val th = strip_premise (strip_premise (SPECL [env,phi,mp] th));
    val th = strip_premise (strip_premise (SPECL [FF,dep,e,w] th));
    val th = strip_premise (strip_premise (strip_premise (SPECL [Delta,ea,R] th)));
  in
    irule th >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    TRY (FIRST_ASSUM (ACCEPT_TAC o MATCH_MP hr_dom)) >> rpt strip_tac
  end (asl,g);

val get_spine =
  qpat_x_assum `CL_Expr_getAppFn w = _` (fn hf =>
    let val sp = REWRITE_RULE [hf] (SPEC (rand (lhs (concl hf))) CL_Expr_mkAppN_getApp)
    in ASSUME_TAC hf >> ASSUME_TAC sp end);

val pi_frame =
  fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
      CL_Expr_looseBVarsBounded_def] >>
  rename1 `CL_Expr_LeavesBounded (CL_Expr_forallE a b)` >>
  `CL_Expr_LeavesBounded a /\ CL_Expr_LeavesBounded b` by
    fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  imp_res_tac CL_Semantics_frame_open2;

val pi_graded =
  fs [CL_Model_Rules_GradedTy_def] >>
  rename1 `!rho. CL_Semantics_Sat L Delta rho ==>
                  CL_Model_WellDenotedTy L rho (CL_Term_Term_pi ta ba)` >>
  `(!rho. CL_Semantics_Sat L Delta rho ==> CL_Model_WellDenotedTy L rho ta) /\
   (!rho. CL_Semantics_Sat L (ta::Delta) rho ==> CL_Model_WellDenotedTy L rho ba)` by
    (irule CL_Semantics_WellDenoted_hoist_piTy' >>
     simp [] >> fs [CL_Model_WellDenotedTy_def]);

val get_agreement = FIRST_ASSUM (ASSUME_TAC o MATCH_MP hr_agree);
val get_dom = FIRST_ASSUM (ASSUME_TAC o MATCH_MP hr_dom);
val scoped_spine =
  get_spine >> fs [CL_Model_Rules_Frame_def] >>
  qpat_x_assum `CL_Expr_mkAppN _ _ = w` (fn sp =>
    ASSUME_TAC sp >> qpat_x_assum `CL_Expr_WScoped dep w` (fn h =>
      ASSUME_TAC h >> strip_assume_tac
        (MATCH_MP CL_Model_wScoped_mkAppN (ONCE_REWRITE_RULE [GSYM sp] h))));

val const_case =
  mono_whnf >> get_agreement >>
  irule CL_Semantics_ConstOn_monoOn >> simp [] >>
  irule CL_Semantics_ConstOn_of_noBVar >>
  fs [CL_Model_Rules_Frame_def] >>
  metis_tac [CL_Model_denote_noBVar_of_nestOcc];



val pi_invert =
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP CL_Verify_denote_forallE_inv) >>
  fs [] >>
  rename1 `CL_Verify_denote m env phi dep a = SOME ta` >>
  rename1 `CL_Verify_denote m env phi (dep + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) = SOME ba` >>
  rename1 `CL_Model_CtxOkP L env m phi dep Delta (CL_Expr_forallE a b)`;

val pi_context =
  `CL_Model_CtxOkP L env m phi dep Delta a /\
   CL_Model_CtxOkP L env m phi dep Delta b` by
     metis_tac [CL_Model_CtxOkP_forallE_ty, CL_Model_CtxOkP_forallE_body] >>
  `CL_Model_CtxOkP L env m phi (dep + 1) (ta::Delta)
     (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)` by
     metis_tac [CL_Model_CtxOkP_openS];

val tele_nil =
  fs [CL_Model_PiPosThen_def, CL_Model_ResultAt_def, CL_Model_Rules_Frame_def,
      CL_Model_HoleRel_def];

fun spec_inputs args th =
  if is_forall (concl th) then
    let val (v,_) = dest_forall (concl th)
    in case List.find (fn (name,_) => name = fst (dest_var v)) args of
       SOME (_,q) => spec_inputs args (Q.SPEC q th)
     | NONE => GEN v (spec_inputs args (SPEC v th))
    end
  else if is_imp (concl th) then
    let val (p,_) = dest_imp (concl th)
    in DISCH p (spec_inputs args (UNDISCH th)) end
  else th;

val frame_branch =
  irule (spec_inputs [("FF",`FF:num`),("ctors",`ctors`),("ts",`ts`)] CL_Model_frame_mono) >>
  simp [CL_Model_MonoJ_def];

val invert_fvar =
  qpat_x_assum `CL_Expr_mkAppN (CL_Expr_fvar _ _) _ = w` (fn sp =>
    qpat_x_assum `CL_Verify_denote _ _ _ _ w = SOME _`
     (strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv o ONCE_REWRITE_RULE [GSYM sp])) >>
  fs [CL_Verify_denote_fvar] >>
  qpat_x_assum `CL_Term_Term_bvar _ = fa` (SUBST_ALL_TAC o SYM) >>
  rename1 `CL_Verify_DenoteSpine _ _ _ dep (CL_Expr_getAppArgs w) vs` >>
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP CL_Model_DenoteSpine_length_eq);

val frame_branch2 = frame_branch >> qexistsl_tac [`FF`,`ts`] >> simp [];

val ctor_head_pre =
  gvs [] >>
  qpat_x_assum `!x crest. Q x ==> _` (qspecl_then [`(cv,nF)`,`crest`] mp_tac) >>
  simp [] >> impl_tac
  >- (fs [CL_fueledOps_def] >> metis_tac []) >> strip_tac >>
  simp [CL_Model_CtorWalked_def];

val ctor_tail_pre =
  qpat_x_assum `CL_Model_ContCover _ _ _ _ ==> !Delta R. _` mp_tac >>
  simp [] >>
  disch_then (qspecl_then [`Delta`, `R`] mp_tac) >> simp [] >>
  disch_then (qspec_then `Q` mp_tac) >> simp [];

val tele_pre =
  fs [GSYM ADD_ASSOC] >> qabbrev_tac `dep = base + j` >>
  pi_invert >> pi_frame >> pi_graded >> pi_context;

val hole_pre = mono_whnf >> scoped_spine >> get_agreement >> invert_fvar >>
  irule CL_Semantics_MonoOn_holeApp >> simp [] >> conj_tac;

val hmem =
  FIRST_ASSUM (mp_tac o MATCH_MP hr_member) >>
  disch_then (qspec_then `i - ctx.nP` mp_tac) >>
  `i - ctx.nP < LENGTH ctx.names /\ ctx.nP + (i - ctx.nP) = i` by
     (fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
  `dep - (i + 1) = dep - 1 - i` by decide_tac >>
  fs [];

val hframe =
  FIRST_ASSUM (mp_tac o MATCH_MP hr_frame) >>
  disch_then (qspecl_then [`i - CL_NestCtx_hiAt ctx 0`,`h`] mp_tac) >>
  `CL_NestCtx_hiAt ctx 0 + (i - CL_NestCtx_hiAt ctx 0) = i` by decide_tac >>
  `dep - (i + 1) = dep - 1 - i` by decide_tac >>
  fs [];

val hole_branch2 = hole_pre >- metis_tac [CL_Model_constOn_spine] >> hmem;

val frame_hole_branch2 = hole_pre >- metis_tac [CL_Model_constOn_spine] >> hframe;

val frame_finish = frame_branch2 >>
  qpat_x_assum `MAP (\x. FST x) grp = _` (ONCE_REWRITE_TAC o single o GSYM) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

val pi_finish =
  mono_whnf >> pi_invert >> pi_frame >> pi_graded >> pi_context >>
  get_agreement >> get_dom >>
  `CL_Semantics_ConstOn L R ta` by
    (irule CL_Semantics_ConstOn_of_noBVar >>
     metis_tac [CL_Model_denote_noBVar_of_nestOcc]) >>
  `CL_Model_HoleRel L env m phi ctx prog (dep + 1) (ta::Delta)
      (CL_Semantics_FrameRel_under L R ta)` by
    (irule CL_Model_HoleRel_under >> metis_tac [CL_Semantics_ConstOn_monoOn]) >>
  irule CL_Semantics_MonoOn_pi >> simp [] >> rpt conj_tac
  >- (fs [CL_Model_WellDenotedTy_def] >> rpt strip_tac >>
      metis_tac [CL_Semantics_Sat_cons]) >>
  qpat_x_assum `!da r. CL_Model_CtxOkP _ _ _ _ (dep + 1) da _ ==> _`
    (qspecl_then [`ta::Delta`, `CL_Semantics_FrameRel_under L R ta`] mp_tac) >> simp [];

val tele_finish = tele_pre >>
  `CL_Semantics_MonoOn L R ta` by
    (qpat_x_assum `!da r. CL_Model_CtxOkP _ _ _ _ dep da a ==> _`
        (qspecl_then [`Delta`,`R`] mp_tac) >> simp []) >>
  `CL_Model_HoleRel L env m phi ctx prog (dep + 1) (ta::Delta)
      (CL_Semantics_FrameRel_under L R ta)` by
    (irule CL_Model_HoleRel_under >> simp []) >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= dep + 1` by decide_tac >>
  `base + (j + 1) = dep + 1` by (fs [markerTheory.Abbrev_def] >> decide_tac) >>
  fs [GSYM ADD1, CL_Model_PiPosThen_def] >>
  qpat_x_assum `!da r. CL_Model_CtxOkP _ _ _ _ (SUC dep) da _ ==> _`
    (qspecl_then [`ta::Delta`,`CL_Semantics_FrameRel_under L R ta`] mp_tac) >> simp [];

val ctor_head2 = ctor_head_pre >> conj_tac
  >- metis_tac [CL_nodup_of_nameNodup] >> qexists_tac `cur` >> simp [] >>
  metis_tac [];

(* Both container rules split the WHNF spine into parameters and indices. *)
val container_pre =
  mono_whnf >>
  rename1 `CL_Expr_getAppFn w = CL_Expr_const n us` >>
  rename1 `CL_nestContainer ctx n = SOME (nPc, LL)` >>
  rename1 `CL_Model_HoleRel L env (FST mp) phi ctx prog dep Delta R` >>
  rename1 `CL_Model_Rules_GradedTy L Delta wa` >>
  scoped_spine >> get_agreement >>
  `CL_Model_ContCover L env (SND mp) ctx` by fs [CL_NestFieldKind_flat_def] >>
  `LENGTH (TAKE nPc (CL_Expr_getAppArgs w)) = nPc` by
     (irule LENGTH_TAKE >> decide_tac) >>
  `LENGTH (DROP nPc (CL_Expr_getAppArgs w)) = nI` by
     (simp [LENGTH_DROP] >> decide_tac) >>
  `!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==> CL_Expr_LeavesBounded x` by
     (qpat_x_assum `CL_Expr_mkAppN _ _ = w` (fn sp =>
         qpat_x_assum `CL_Expr_LeavesBounded w` (fn h =>
           ASSUME_TAC (ONCE_REWRITE_RULE [GSYM sp] h))) >>
      fs [CL_Expr_LeavesBounded_def] >>
      metis_tac [CL_Model_leaves_mkAppN_arg,MEM_TAKE]) >>
  `!isa. CL_Verify_DenoteSpine (FST mp) env phi dep (DROP nPc (CL_Expr_getAppArgs w)) isa ==>
          !v. MEM v isa ==> CL_Semantics_ConstOn L R v` by
     metis_tac [CL_Model_constOn_spine, MEM_DROP_IMP] >>
  `CL_NestCtx_hiAt ctx 0 <= CL_NestCtx_hiAt ctx (LENGTH prog)` by simp [CL_NestCtx_hiAt_def] >>
  `!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
       CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\
       CL_Expr_looseBVarsBounded 0 x` by
     (rpt strip_tac
      >- (FIRST_ASSUM (fn h => irule h >> simp [] >> NO_TAC) ORELSE
          (irule CL_Expr_WScoped_mono >> qexists_tac `CL_NestCtx_hiAt ctx 0` >> simp [])) >>
      irule CL_Expr_bvarB_le >> simp [] >> metis_tac []) >>
  `CL_Verify_denote (FST mp) env phi dep
      (CL_Expr_mkAppN (CL_Expr_const n us)
        (TAKE nPc (CL_Expr_getAppArgs w) ++ DROP nPc (CL_Expr_getAppArgs w))) = SOME wa /\
   CL_Model_CtxOkP L env (FST mp) phi dep Delta
      (CL_Expr_mkAppN (CL_Expr_const n us)
        (TAKE nPc (CL_Expr_getAppArgs w) ++ DROP nPc (CL_Expr_getAppArgs w)))` by
    fs [TAKE_DROP];

val cont_new_case =
  container_pre >>
  `?cv caps. CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps)` by
    (fs [CL_Model_ContCover_def] >> metis_tac [CL_Model_nestContainer_find]) >>
  `?D mm. MEM D (SND mp) /\ mm < D.k /\ CL_Model_LfpDatum_member D mm = n` by
    (fs [CL_Model_ContCover_def] >> metis_tac []) >>
  `?lps. (!mm'. mm' < D.k ==> ?cv1 caps1.
      CL_Env_findQ env (CL_Model_LfpDatum_member D mm') = SOME (CL_ConstantInfo_indInfo cv1 caps1) /\
      cv1.levelParams = lps) /\ (!psi. LENGTH (D.params psi) = nPc) /\ cv.levelParams = lps /\
      ((?L'. CL_nestContainer ctx n = SOME (nPc,L') /\ L' <> []) \/ ALL_DISTINCT lps)` by
    metis_tac [CL_Model_contBlock_facts] >>
  `LENGTH us = LENGTH lps` by
    (qpat_x_assum `CL_Expr_mkAppN _ _ = w` (fn sp =>
      qpat_x_assum `CL_Verify_denote _ _ _ _ w = SOME _`
       (strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv o ONCE_REWRITE_RULE [GSYM sp])) >>
      drule_all CL_Model_Rules_denote_const_arityK >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  `n = FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))` by
    (Cases_on `grp` >> fs [CL_List_headD_def, CL_List_headQ_def]) >>
  irule CL_Model_contNew_mono >> simp [];

val cont_hit_pre = container_pre >> irule CL_Model_contHit_mono >> simp [CL_ProgScoped_nil];

val cont_new_finish = cont_new_case >>
  qexistsl_tac [`D`,`Delta`,`FF`,`ctx`,`cty`,`dep`, `TAKE nPc (CL_Expr_getAppArgs w)`,
    `env`,`grp`,`DROP nPc (CL_Expr_getAppArgs w)`,`lps`,`mm`,`mp`,`phi`,`prog`,`us`] >>
  simp [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac [];

val cont_hit_finish = cont_hit_pre >>
  qexistsl_tac [`Delta`,`FF`,`ctx`,`cty`,`dep`,`TAKE nPc (CL_Expr_getAppArgs w)`,
    `env`,`grp`,`DROP nPc (CL_Expr_getAppArgs w)`,`mp`,`n`,`phi`,`prog`,`[]`,`ts`,`us`] >>
  simp [CL_ProgScoped_nil] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac [];

(* Lean: ConLeche.Model.posD_mono  Model_Inductives_PosDerivMono.lean:644 *)
Theorem CL_Model_posD_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(ctx:CL_NestCtx) (FF:num) (j:CL_PosJ) (ts:CL_PosTree list).
          CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx j ts ==>
          CL_Model_MonoJ L env mp phi ctx FF j))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> disch_tac >>
  qx_genl_tac [`ctx`,`FF`] >>
  match_mp_tac (BETA_RULE (Q.SPECL
    [`CL_fueledOps CL_CheckMode_verified FF`, `env:CL_Env`, `ctx:CL_NestCtx`,
     `\j ts. CL_Model_MonoJ (L:'V CL_SetTheory_ops) env mp phi ctx FF j`]
    CL_PosD_strongind)) >>
  rpt conj_tac >> simp [CL_Model_MonoJ_def] >> rpt strip_tac
  >| [const_case, pi_finish, hole_branch2, frame_hole_branch2,
      cont_new_finish, cont_hit_finish, frame_finish, ctor_head2,
      ctor_tail_pre >> impl_tac >- first_assum ACCEPT_TAC >> simp [],
      tele_nil, tele_finish]
QED
