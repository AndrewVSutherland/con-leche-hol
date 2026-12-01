Theory CL3_Model_Inductives_BlockPosRun_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CL_Semantics_Tower_TowerKit_1 CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env
  CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Denote_IndFrame_1 CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CL_Model_WellDenotedTransport_1 CLT_Semantics_Tower_TowerKit
  CLT3_Kernel_Inductives_BlockInstall CLT_Term_Subst CLT_Kernel_Level CL_Model_OpenedCtx_1 CLT_Semantics_Sat
  CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Model_Currency
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_CtxOkP_1
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
  CL3_Model_Inductives_BlockPosRun_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality br_oel_append:
  oEL i (xs ++ ys) = if i < LENGTH xs then oEL i xs else oEL (i - LENGTH xs) ys
Proof
  Cases_on `i < LENGTH xs` >> simp [oEL_THM, EL_APPEND1, EL_APPEND2] >>
  `i - LENGTH xs < LENGTH ys <=> i < LENGTH xs + LENGTH ys` by decide_tac >>
  `i < LENGTH xs + LENGTH ys ==> 0 < LENGTH ys` by decide_tac >>
  metis_tac []
QED

Triviality br_oel_mem:
  MEM x xs <=> ?i. oEL i xs = SOME x
Proof
  simp [MEM_EL, oEL_EQ_EL]
QED

Triviality br_oel_take:
  i < n ==> oEL i (TAKE n xs) = oEL i xs
Proof
  strip_tac >> simp [oEL_THM, LENGTH_TAKE_EQ, EL_TAKE] >>
  `i < (if n <= LENGTH xs then n else LENGTH xs) <=> i < LENGTH xs` by
    (Cases_on `n <= LENGTH xs` >> simp [] >> decide_tac) >> simp []
QED

Triviality br_openers:
  CL_openPisAtFvars n e 0 = SOME (fvs, b) /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_constsResolve env e ==>
  LENGTH fvs = n /\
  (!i x. oEL i fvs = SOME x ==> ?ty. x = CL_Expr_fvar i ty) /\
  (!x. MEM x fvs ==> CL_Expr_WScoped n x) /\
  (!x. MEM x fvs ==> CL_Verify_ConstsBound env x) /\
  (!x. MEM x fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) /\
  (!x l. MEM x fvs /\ MEM l (CL_Expr_fvarLeaves x) ==>
      MEM (CL_Expr_fvar (FST l) (SND l)) fvs)
Proof
  strip_tac >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) []) CL_openPisAtFvars_index >>
  `CL_Expr_WScoped 0 e` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  drule_all CL_openPisAtFvars_WScoped >> simp [] >> strip_tac >>
  drule_all CL_Verify_openPisAtFvars_bounded >> strip_tac >>
  drule_all CL_Model_openPisAtFvars_constsResolve >> strip_tac >>
  drule_then assume_tac CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
  simp [] >> conj_tac >- metis_tac [CL_Verify_constsBound_of_constsResolve] >>
  rpt strip_tac >> drule_then (qspec_then `l` mp_tac) CL_Verify_openPisAtFvars_leaves >>
  simp [] >> metis_tac []
QED

Triviality br_former_input:
  CL_Model_FormerInEnv L env m cv caps ==>
  ~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type /\
  CL_Expr_constsResolve env cv.type
Proof
  simp [CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >> rpt strip_tac >> fs []
QED

Triviality br_param_doms:
  CL_openPisAtFvars n e 0 = SOME (fvs,b) /\
  CL_Verify_denote m env psi 0 e = SOME (CL_Semantics_mkPisAV ds B) /\
  n <= LENGTH ds ==>
  !i x. oEL i fvs = SOME x ==>
    CL_Verify_denote m env psi i (CL_Expr_fvarTypeD x) =
      SOME (CL_List_getD (TAKE n ds) i CL_Term_instInhabitedTerm)
Proof
  strip_tac >> drule_all CL_Model_denote_openPis >>
  simp [CL_Model_stripPisAV_mkPisAV_take] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs [CL_List_getD_def, CL_Option_getD_def]
QED

Triviality br_ctx_entry:
  i < LENGTH xs ==>
  oEL (LENGTH xs - 1 - i) (REVERSE xs) = SOME (CL_List_getD xs i fallback)
Proof
  strip_tac >>
  `LENGTH xs - 1 - i < LENGTH xs /\ PRE (LENGTH xs - (LENGTH xs - 1 - i)) = i`
    by decide_tac >>
  simp [oEL_THM, EL_REVERSE, CL_List_getD_def, CL_Option_getD_def]
QED

Triviality br_take_count:
  n <= k ==> TAKE n (COUNT_LIST k) = COUNT_LIST n
Proof
  strip_tac >> simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, LENGTH_TAKE, EL_TAKE, EL_COUNT_LIST]
QED

(* The opener theorem uses the trusted T3 destructor; the earlier
   parameter lemmas use the identical T2 destructor. *)
Triviality br_fvarTypeD_eq:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases_on `e` >> simp [DB.fetch "CLT3_Kernel_ExprOps" "CL_Expr_fvarTypeD_def",
                        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.blockHoleCtx_canon  Model_Inductives_BlockPosRun.lean:260 *)
Theorem CL_Model_blockHoleCtx_canon:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (d:'V CL_Model_BlockData) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockNamesOk d formers ==>
          (!(c:num) (cvTb:CL_ConstantVal).
             oEL c formers = SOME cvTb ==>
             CL_Model_FormerInEnv L env m cvTb (CL_blockCapsAt p1 c isRec) /\
             CL_Model_FormerData L env m cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort (d.ppsM c)) ==>
          (!(t:num).
             t < d.k ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho)) ==>
          (!(p:CL_BlockShape).
             CL_BlockShape_memberNames p = d.memberNames ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
             p.nP = d.nP ==>
             d.k = LENGTH d.memberNames ==>
             (!(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
                CL_List_headQ formers = SOME cvTa0 ==>
                CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) ==>
                CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes ==>
                (!(x:CL_Expr).
                   (!(l:num # CL_Expr).
                      MEM l (CL_Expr_fvarLeaves x) ==>
                      (?(a:CL_Expr). MEM a (fvsP ++ holes) /\ MEM l (CL_Expr_fvarLeaves a))) ==>
                   CL_Model_CtxOkP L env m psi (d.nP + d.k) (REVERSE (CL_Model_BlockData_holeCtx d psi)) x /\
                   CL_Expr_LeavesBounded x /\
                   (!(l:num # CL_Expr).
                      MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (fvsP ++ holes)) /\
                   (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> CL_Verify_ConstsBound env (SND l)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `nn = d.nP` >> qabbrev_tac `kk = d.k` >>
  qabbrev_tac `ctx = CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)` >>
  `ctx.names = d.memberNames /\ ctx.nP = nn /\ ctx.params = fvsP /\ ctx.formers = formers`
    by simp [Abbr `ctx`, CL_BlockShape_nestCtx_def] >>
  `CL_openPisAtFvars nn cvTa0.type 0 = SOME (fvsP,rest)` by metis_tac [] >>
  `oEL 0 formers = SOME cvTa0` by (Cases_on `formers` >> fs [CL_List_headQ_def, oEL_def]) >>
  `!t cv. oEL t formers = SOME cv ==>
    CL_Model_FormerData L env m cv (nn + CL_Model_BlockData_nIdxAt d t) d.resSort (d.ppsM t) /\
    ~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type /\ CL_Expr_constsResolve env cv.type`
    by metis_tac [br_former_input] >>
  qpat_assum `!t cv. oEL t formers = SOME cv ==> CL_Model_FormerData _ _ _ cv _ _ _ /\ _`
    (qspecl_then [`0`,`cvTa0`] (drule_then strip_assume_tac)) >>
  drule_all br_openers >> strip_tac >>
  `LENGTH formers = kk` by fs [CL_Model_BlockNamesOk_def] >>
  `LENGTH holes = kk` by metis_tac [CL_nestHoles_length] >>
  qabbrev_tac `pars = CL_Model_BlockData_params d psi` >>
  qabbrev_tac `base = \t. CL_Semantics_mkPisAV (DROP nn (d.ppsM t psi))
                              (CL_Term_Term_sort (CL_Level_eval psi d.resSort))` >>
  qabbrev_tac `hty = \t. CL_Term_Term_liftN t (base t) 0` >>
  qabbrev_tac `ts = pars ++ MAP hty (COUNT_LIST kk)` >>
  `CL_Model_BlockData_holeCtx d psi = ts` by
    simp [Abbr `ts`, Abbr `hty`, Abbr `base`, Abbr `pars`,
          CL_Model_BlockData_holeCtx_def, CL_Model_BlockData_w_def] >>
  `!t. t < kk ==> ?cv ty.
      CL_Model_FormerData L env m cv (nn + CL_Model_BlockData_nIdxAt d t) d.resSort (d.ppsM t) /\
      (!dd. nn <= dd ==> CL_Verify_denote m env psi dd ty =
                           SOME (CL_Term_Term_liftN (dd - nn) (base t) 0)) /\
      CL_Expr_WScoped nn ty /\ CL_Expr_looseBVarsBounded 0 ty /\ CL_Verify_ConstsBound env ty /\
      (!l. MEM l (CL_Expr_fvarLeaves ty) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvsP) /\
      oEL t holes = SOME (CL_Expr_fvar (nn + t) ty)` by (
    rpt strip_tac >>
    `t < LENGTH ctx.names` by metis_tac [] >>
    drule_all CL_nestHoles_getElemQ >> strip_tac >>
    `oEL t formers = SOME cv /\ CL_instPisWith fvsP cv.type = SOME ty /\
       oEL t holes = SOME (CL_Expr_fvar (nn + t) ty)` by metis_tac [] >>
    qpat_assum `!t cv. oEL t formers = SOME cv ==> CL_Model_FormerData _ _ _ cv _ _ _ /\ _`
      (qspecl_then [`t`,`cv`] (drule_then strip_assume_tac)) >>
    drule_all CL_Model_formerHoleTy_at >> strip_tac >>
    qexistsl_tac [`cv`,`ty`] >> simp [Abbr `base`] >> metis_tac []) >>
  `!a. MEM a holes ==> ?t ty. t < kk /\ a = CL_Expr_fvar (nn + t) ty /\
      CL_Expr_WScoped nn ty /\ CL_Expr_looseBVarsBounded 0 ty /\ CL_Verify_ConstsBound env ty /\
      (!l. MEM l (CL_Expr_fvarLeaves ty) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvsP)` by (
    rpt strip_tac >>
    `?i. oEL i holes = SOME a` by metis_tac [br_oel_mem] >>
    `i < kk` by fs [oEL_EQ_EL] >>
    qpat_assum `!t. t < kk ==> ?cv ty. _` (qspec_then `i` (drule_then strip_assume_tac)) >>
    qexistsl_tac [`i`,`ty`] >> fs []) >>
  `LENGTH (d.ppsM 0 psi) = nn + CL_Model_BlockData_nIdxAt d 0 /\
   CL_Verify_denote m env psi 0 cvTa0.type = SOME (CL_Semantics_mkPisAV (d.ppsM 0 psi)
       (CL_Term_Term_sort (CL_Level_eval psi d.resSort)))` by fs [CL_Model_FormerData_def] >>
  `nn <= LENGTH (d.ppsM 0 psi)` by fs [] >>
  `LENGTH pars = nn` by simp [Abbr `pars`, CL_Model_BlockData_params_def, LENGTH_TAKE, MIN_DEF] >>
  `LENGTH ts = nn + kk` by simp [Abbr `ts`, LENGTH_COUNT_LIST] >>
  `!i. i < nn ==> CL_List_getD ts i CL_Term_instInhabitedTerm = CL_List_getD pars i CL_Term_instInhabitedTerm`
    by simp [Abbr `ts`, CL_List_getD_def, br_oel_append] >>
  `!t. t < kk ==> CL_List_getD ts (nn + t) CL_Term_instInhabitedTerm = hty t` by (
    rpt strip_tac >> `~(nn + t < nn) /\ nn + t - nn = t` by decide_tac >>
    simp [Abbr `ts`, CL_List_getD_def, CL_Option_getD_def, br_oel_append, oEL_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]) >>
  `!i a. oEL i fvsP = SOME a ==> CL_Verify_denote m env psi i (CL_Expr_fvarTypeD a) =
      SOME (CL_List_getD pars i CL_Term_instInhabitedTerm)` by (
    simp [Abbr `pars`, CL_Model_BlockData_params_def] >> metis_tac [br_param_doms]) >>
  `!i a. oEL i (fvsP ++ holes) = SOME a ==> (?ty. a = CL_Expr_fvar i ty) /\
      CL_Verify_denote m env psi i (CL_Expr_fvarTypeD a) =
        SOME (CL_List_getD ts i CL_Term_instInhabitedTerm)` by (
    rpt gen_tac >> Cases_on `i < nn`
    >- (simp [br_oel_append] >> metis_tac []) >>
    simp [br_oel_append] >> strip_tac >>
    `i - nn < kk` by fs [oEL_EQ_EL] >>
    qpat_assum `!t. t < kk ==> ?cv ty. _` (qspec_then `i - nn` (drule_then strip_assume_tac)) >>
    `nn + (i - nn) = i /\ nn <= i` by decide_tac >>
    `CL_List_getD ts i CL_Term_instInhabitedTerm = hty (i - nn)` by metis_tac [] >>
    `a = CL_Expr_fvar i ty` by metis_tac [optionTheory.SOME_11] >>
    simp [CL_Expr_fvarTypeD_def, Abbr `hty`]) >>
  `!a. MEM a (fvsP ++ holes) ==> CL_Expr_WScoped (nn + kk) a /\
      CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD a) /\
      CL_Verify_ConstsBound env (CL_Expr_fvarTypeD a)` by (
    PURE_REWRITE_TAC [MEM_APPEND] >> rpt gen_tac >> strip_tac >- (
      `?i. oEL i fvsP = SOME a` by metis_tac [br_oel_mem] >>
      `?ty. a = CL_Expr_fvar i ty` by metis_tac [] >>
      `CL_Expr_WScoped (nn + kk) a` by metis_tac [CL_Expr_WScoped_mono, LESS_EQ_ADD] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD a)` by metis_tac [] >>
      `CL_Verify_ConstsBound env a` by metis_tac [] >>
      `CL_Verify_ConstsBound env (CL_Expr_fvarTypeD a)`
        by metis_tac [CL_Expr_fvarTypeD_def, CL_Verify_constsBound_fvar] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
    qpat_assum `!a. MEM a holes ==> ?t ty. _` (drule_then strip_assume_tac) >>
    `CL_Expr_WScoped (nn + t) ty` by metis_tac [CL_Expr_WScoped_mono, LESS_EQ_ADD] >>
    `nn + t < nn + kk` by decide_tac >>
    ASM_REWRITE_TAC [CL_Expr_WScoped_def, CL_Expr_fvarTypeD_def] >> metis_tac []) >>
  `!i. i < nn + kk ==> oEL (nn + kk - 1 - i) (REVERSE ts) =
                       SOME (CL_List_getD ts i CL_Term_instInhabitedTerm)` by metis_tac [br_ctx_entry] >>
  `!i sigma. i < nn + kk ==> CL_Semantics_Sat L (DROP (nn + kk - i) (REVERSE ts)) sigma ==>
      CL_Model_WellDenotedTy L sigma (CL_List_getD ts i CL_Term_instInhabitedTerm)` by (
    rpt gen_tac >> strip_tac >>
    `nn + kk - i <= LENGTH ts /\ LENGTH ts - (nn + kk - i) = i` by fs [] >>
    simp [DROP_REVERSE, BUTLASTN_TAKE] >> disch_tac >> Cases_on `i < nn`
    >- (
      `TAKE i ts = TAKE i (d.ppsM 0 psi)` by (
        `i <= nn` by decide_tac >>
        simp [Abbr `ts`, Abbr `pars`, CL_Model_BlockData_params_def, TAKE_APPEND1, TAKE_TAKE_MIN, MIN_DEF]) >>
      `i < LENGTH (d.ppsM 0 psi)` by decide_tac >>
      `?a. oEL i (d.ppsM 0 psi) = SOME a` by simp [oEL_THM] >>
      `CL_List_getD ts i CL_Term_instInhabitedTerm = a` by
        simp [Abbr `pars`, CL_Model_BlockData_params_def, CL_List_getD_def, CL_Option_getD_def, br_oel_take] >>
      `!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_WellDenoted L rho
        (CL_Semantics_mkPisAV (d.ppsM 0 psi) (CL_Term_Term_sort (CL_Level_eval psi d.resSort)))`
        by fs [CL_Model_FormerData_def] >>
      drule_then (drule_then (qspec_then `i` (qspec_then `a` mp_tac))) CL_Model_wellDenoted_mkPisAV_dom >>
      simp [] >> metis_tac []) >>
    qabbrev_tac `t = i - nn` >>
    `t < kk /\ nn + t = i` by (simp [Abbr `t`] >> decide_tac) >>
    `TAKE i ts = pars ++ MAP hty (COUNT_LIST t)` by (
      `nn <= i /\ t <= kk` by decide_tac >>
      `i - nn = t` by (simp [Abbr `t`]) >>
      simp [Abbr `ts`, rich_listTheory.TAKE_APPEND2, GSYM MAP_TAKE, br_take_count]) >>
    `CL_Semantics_Sat L (REVERSE pars) (CL_Semantics_shiftE t 0 sigma)` by (
      `CL_Semantics_Sat L (REVERSE (MAP hty (COUNT_LIST t)) ++ REVERSE pars) sigma`
        by fs [REVERSE_APPEND] >>
      drule_all CL_Semantics_Sat_drop >> disch_then (qspec_then `t` mp_tac) >>
      `LENGTH (REVERSE (MAP hty (COUNT_LIST t))) = t` by simp [LENGTH_COUNT_LIST] >>
      simp [CL_Semantics_shiftE_def] >>
      metis_tac [DROP_LENGTH_APPEND]) >>
    `CL_List_getD ts i CL_Term_instInhabitedTerm = hty t` by metis_tac [] >>
    simp [Abbr `hty`, CL_Model_WellDenotedTy_liftN] >>
    qpat_x_assum `!t. t < kk ==> ?cv ty. _` (qspec_then `t` mp_tac) >> simp [] >> strip_tac >>
    `CL_Semantics_Sat L (REVERSE (TAKE nn (d.ppsM t psi))) (CL_Semantics_shiftE t 0 sigma)` by (
      qpat_x_assum `!t. t < kk ==> !rho. _` (qspec_then `t` mp_tac) >> simp [Abbr `pars`] >> fs [Abbr `pars`]) >>
    `!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_WellDenoted L rho
        (CL_Semantics_mkPisAV (d.ppsM t psi) (CL_Term_Term_sort (CL_Level_eval psi d.resSort)))`
        by fs [CL_Model_FormerData_def] >>
    simp [CL_Model_WellDenotedTy_def, Abbr `base`, CL_Semantics_IsTy_mkPisAV_sort] >>
    drule_then (qspec_then `nn` (drule_then mp_tac)) CL_Model_wellDenoted_mkPisAV_drop >>
    simp [] >> metis_tac []) >>
  `!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (fvsP ++ holes)` by (
    rpt strip_tac >>
    qpat_assum `!l. MEM l (CL_Expr_fvarLeaves x) ==> ?a. _` (drule_then strip_assume_tac) >>
    `MEM a fvsP \/ MEM a holes` by fs [MEM_APPEND]
    >- metis_tac [MEM_APPEND] >>
    qpat_assum `!a. MEM a holes ==> ?t ty. _` (drule_then strip_assume_tac) >>
    `(l = (nn + t,ty)) \/ MEM l (CL_Expr_fvarLeaves ty)` by fs [CL_Expr_fvarLeaves_def] >>
    fs [MEM_APPEND] >> metis_tac []) >>
  `!l. MEM l (CL_Expr_fvarLeaves x) ==> FST l < nn + kk` by (
    rpt strip_tac >>
    `?i. oEL i (fvsP ++ holes) = SOME (CL_Expr_fvar (FST l) (SND l))` by metis_tac [br_oel_mem] >>
    `?ty. CL_Expr_fvar (FST l) (SND l) = CL_Expr_fvar i ty` by metis_tac [] >>
    fs [oEL_EQ_EL]) >>
  `CL_Model_CtxOkP L env m psi (nn + kk) (REVERSE ts) x` by (
    qpat_assum `CL_SetTheory L` (fn hL =>
      qpat_assum `CL_Model_EnvModel L env m` (fn hm =>
        qspecl_then [`psi`,`nn + kk`,`fvsP ++ holes`,
          `\i. CL_List_getD ts i CL_Term_instInhabitedTerm`,`REVERSE ts`] mp_tac
          (MATCH_MP (MATCH_MP CL_Model_ctxOkP_of_openers hL) hm))) >>
    PURE_REWRITE_TAC [LENGTH_REVERSE, br_fvarTypeD_eq] >> BETA_TAC >>
    ntac 4 (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> metis_tac []))) >>
    disch_then (qspecl_then [`x`,`nn + kk`] mp_tac) >>
    ntac 4 (impl_tac >- (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> metis_tac []))) >>
    simp []) >>
  rpt conj_tac
  >- metis_tac []
  >- (PURE_REWRITE_TAC [CL_Expr_LeavesBounded_def] >> metis_tac [CL_Expr_fvarTypeD_def])
  >- first_assum ACCEPT_TAC
  >- metis_tac [CL_Expr_fvarTypeD_def]
QED
