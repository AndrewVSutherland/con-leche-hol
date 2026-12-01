Theory CL3_Verify_Inductives_DirectInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CL_Kernel_ExprOps_1
  CLT3_Kernel_Core CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs CLT_Kernel_Name
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CL_Kernel_Expr_2
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CL3_Kernel_TypeChecker_1 CL3_Verify_ExceptBind_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_BridgeWfImp_1
  CL3_Verify_Extend_Inversions_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_Inductives_DirectInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.FieldSorts  Verify_Inductives_DirectInv.lean:257 *)
Definition CL_FieldSorts_def:
  (CL_FieldSorts : CL_CheckMode -> num -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Level list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    (j:num)
    (sorts:CL_Level list) <=>
    LENGTH sorts = j /\
    (!(i:num).
       i < j ==>
       (?(fv:CL_Expr) (ty:CL_Expr) (u:CL_Level).
          oEL i fvs = SOME fv /\
          oEL i sorts = SOME u /\
          CL_inferTypeCore mode F env FF (nP + i) (CL_Expr_fvarTypeD fv) = CL_Except_ok ty /\
          CL_ensureSortCore mode F env FF (nP + i) ty = CL_Except_ok u /\
          (~isProp ==> CL_Level_leq u s = SOME T) /\
          (isProp ==> large ==> CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs)))
End

Theorem direct_unwrap_ok[local]:
  CL_unwrapOr_CheckM x err = CL_Except_ok a <=> x = SOME a
Proof
  Cases_on ‘x’ >> simp [CL_unwrapOr_CheckM_def]
QED

Theorem direct_lift_ok[local]:
  CL_liftFueled_CheckM msg x = CL_Except_ok a <=> x = SOME a
Proof
  Cases_on ‘x’ >> simp [CL_liftFueled_CheckM_def]
QED

Theorem direct_oEL_snoc[local]:
  i <= LENGTH xs ==> oEL i (xs ++ [x]) =
    if i = LENGTH xs then SOME x else oEL i xs
Proof
  rw [oEL_THM, EL_APPEND_EQN] >> fs [EL] >> decide_tac
QED

(* Lean: ConLeche.checkStructFieldSortsI_inv  Verify_Inductives_DirectInv.lean:272 *)
Theorem CL_checkStructFieldSortsI_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (isProp:bool) (large:bool) (s:CL_Level) (nP:num) (FF:num) (fvs:CL_Expr list) (idxArgs:CL_Expr list) (j:num).
    CL_checkStructFieldSortsI_CheckM (CL_fueledOps mode FF) env isProp large s nP fvs idxArgs j =
      CL_Except_ok () ==>
    (?(sorts:CL_Level list). CL_FieldSorts mode FF env isProp large s nP fvs idxArgs j sorts)
Proof
  ntac 9 gen_tac >> Induct_on ‘j’
  >- (strip_tac >> qexists_tac ‘[]’ >> simp [CL_FieldSorts_def])
  >> simp [Once CL_checkStructFieldSortsI_CheckM_def, CL_Except_bind_ok,
           direct_unwrap_ok, CL_fueledOps_def, LET_THM] >> strip_tac
  >> rename1 ‘oEL j fvs = SOME fv’
  >> rename1 ‘CL_inferTypeCore _ _ _ _ _ _ = CL_Except_ok ty’
  >> rename1 ‘CL_ensureSortCore _ _ _ _ _ ty = CL_Except_ok u’
  >> ‘CL_checkStructFieldSortsI_CheckM (CL_fueledOps mode FF) env isProp large s nP fvs idxArgs j =
         CL_Except_ok () /\
      (~isProp ==> CL_Level_leq u s = SOME T) /\
      (isProp ==> large ==> CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs)’ by
    (Cases_on ‘isProp’ >> Cases_on ‘large’ >>
     fs [CL_fueledOps_def, CL_Except_bind_ok, direct_lift_ok, CL_Except_bind_simps,
         AllCaseEqs()] >> metis_tac [])
  >> ‘?rest. CL_FieldSorts mode FF env isProp large s nP fvs idxArgs j rest’ by
      (first_x_assum irule >> simp [CL_fueledOps_def])
  >> qexists_tac ‘rest ++ [u]’ >> fs [CL_FieldSorts_def, ADD1]
  >> rpt strip_tac >> ‘i <= j’ by decide_tac
  >> simp [direct_oEL_snoc] >> Cases_on ‘i = j’
  >- (gvs [] >> metis_tac [])
  >> ‘i < j’ by decide_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.SumCtorRun  Verify_Inductives_DirectInv.lean:346 *)
Definition CL_SumCtorRun_def:
  (CL_SumCtorRun : CL_CheckMode -> num -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> num -> CL_ConstantVal -> CL_ConstantVal -> CL_Level list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvC:CL_ConstantVal)
    (nF:num)
    (cvTa:CL_ConstantVal)
    (cvCa:CL_ConstantVal)
    (sorts:CL_Level list) <=>
    (cvCa = cvC /\ CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cvC F F F = CL_Except_ok ()) /\
    (?(cbs:CL_Expr list) (es:CL_Expr list).
       CL_Expr_stripPis (nP + nF) cvCa.type =
         SOME (cbs, CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (CL_structPsAt nF nP ++ es)) /\
       LENGTH es = nIdx) /\
    (?(fvsP:CL_Expr list) (crest:CL_Expr) (tfvs:CL_Expr list) (trest:CL_Expr) (xFvs:CL_Expr list) (idxArgs:CL_Expr list).
       CL_openPisAtFvars nP cvCa.type 0 = SOME (fvsP, crest) /\
       CL_openPisAtFvars nP cvTa.type 0 = SOME (tfvs, trest) /\
       CL_checkStructDomsAt_CheckM (CL_fueledOps mode FF) env 0 fvsP (MAP CL_Expr_fvarTypeD tfvs) nP =
         CL_Except_ok () /\
       CL_openPisAtFvars nF crest nP =
         SOME (xFvs, CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs)) /\
       LENGTH idxArgs = nIdx /\
       (!(x:CL_Expr). MEM x xFvs ==> CL_Expr_constsResolve env0 (CL_Expr_fvarTypeD x)) /\
       (!(e:CL_Expr). MEM e idxArgs ==> CL_Expr_constsResolve env0 e) /\
       CL_FieldSorts mode FF env isProp large resSort nP xFvs idxArgs nF sorts)
End

Theorem direct_guard_ok[local]:
  (if b then m else CL_Except_error e) = CL_Except_ok a <=> b /\ m = CL_Except_ok a
Proof
  Cases_on ‘b’ >> simp []
QED

Theorem direct_uncurry[local]:
  UNCURRY f p = f (FST p) (SND p)
Proof
  Cases_on ‘p’ >> simp []
QED

Theorem direct_residual_exact[local]:
  CL_Expr_getAppFn e = f /\ TAKE nP (CL_Expr_getAppArgs e) = ps ==>
  CL_Expr_mkAppN f (ps ++ DROP nP (CL_Expr_getAppArgs e)) = e
Proof
  metis_tac [TAKE_DROP, CL_Expr_mkAppN_getApp]
QED

(* Lean: ConLeche.checkSumCtor_inv  Verify_Inductives_DirectInv.lean:368 *)
Theorem CL_checkSumCtor_inv:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (nF:num) (FF:num).
    CL_checkSumCtor_CheckM (CL_fueledOps mode FF) env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa =
      CL_Except_ok () ==>
    (?(sorts:CL_Level list).
       CL_SumCtorRun mode FF env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa cvC sorts)
Proof
  simp [CL_checkSumCtor_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok,
        direct_unwrap_ok, direct_guard_ok, direct_uncurry, LET_THM] >>
  rpt gen_tac >> strip_tac
  >> rename1 ‘CL_Expr_stripPis _ _ = SOME cp’
  >> rename1 ‘CL_openPisAtFvars nP (cvC:CL_ConstantVal).type 0 = SOME cq’
  >> rename1 ‘CL_openPisAtFvars nP (cvTa:CL_ConstantVal).type 0 = SOME tq’
  >> rename1 ‘CL_openPisAtFvars nF (SND cq) nP = SOME xq’
  >> drule_then strip_assume_tac CL_checkStructFieldSortsI_inv
  >> rename1 ‘CL_FieldSorts _ _ _ _ _ _ _ _ _ _ sorts’
  >> fs [CL_structCtorResidOk_def, EVERY_MEM]
  >> qexists_tac ‘sorts’ >> simp [CL_SumCtorRun_def]
  >> conj_tac
  >- (qexistsl_tac [‘FST cp’, ‘DROP nP (CL_Expr_getAppArgs (SND cp))’] >>
      ‘CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps))
         (CL_structPsAt nF nP ++ DROP nP (CL_Expr_getAppArgs (SND cp))) = SND cp’ by
        (irule direct_residual_exact >> simp []) >>
      Cases_on ‘cp’ >> fs [])
  >> qexistsl_tac [‘FST cq’, ‘SND cq’, ‘FST tq’, ‘SND tq’, ‘FST xq’,
                   ‘DROP nP (CL_Expr_getAppArgs (SND xq))’]
  >> ‘CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps))
        (FST cq ++ DROP nP (CL_Expr_getAppArgs (SND xq))) = SND xq’ by
     (irule direct_residual_exact >> simp [])
  >> simp []
QED

(* Lean: ConLeche.SumCtorsRun  Verify_Inductives_DirectInv.lean:425 *)
Definition CL_SumCtorsRun_def:
  (CL_SumCtorsRun : CL_CheckMode -> num -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> (CL_ConstantVal # num) list -> CL_Level list list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    (cs:(CL_ConstantVal # num) list)
    (ctorList:(CL_ConstantVal # num) list)
    (sortss:CL_Level list list) <=>
    LENGTH ctorList = LENGTH cs /\
    LENGTH sortss = LENGTH cs /\
    (!(j:num) (c:CL_ConstantVal # num) (ctor:CL_ConstantVal # num).
       oEL j cs = SOME c ==>
       oEL j ctorList = SOME ctor ==>
       SND ctor = SND c /\
       (?(sorts:CL_Level list).
          oEL j sortss = SOME sorts /\
          CL_SumCtorRun mode FF env0 env TT lps nP nIdx resSort isProp large (FST c) (SND c) cvTa (FST ctor)
            sorts))
End

(* Lean: ConLeche.checkSumCtors_inv  Verify_Inductives_DirectInv.lean:436 *)
Theorem CL_checkSumCtors_inv:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvTa:CL_ConstantVal) (FF:num) (cs:(CL_ConstantVal # num) list).
    CL_checkSumCtors_CheckM (CL_fueledOps mode FF) env0 env TT lps nP nIdx resSort isProp large cvTa cs =
      CL_Except_ok () ==>
    (?(sortss:CL_Level list list).
       CL_SumCtorsRun mode FF env0 env TT lps nP nIdx resSort isProp large cvTa cs cs sortss)
Proof
  ntac 12 gen_tac >> Induct_on ‘cs’
  >- (strip_tac >> qexists_tac ‘[]’ >> simp [CL_SumCtorsRun_def, oEL_def])
  >> simp [Once CL_checkSumCtors_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac
  >> drule_then strip_assume_tac CL_checkSumCtor_inv
  >> ‘?srest. CL_SumCtorsRun mode FF env0 env TT lps nP nIdx resSort isProp large cvTa cs cs srest’ by
      (first_x_assum irule >> simp [])
  >> qexists_tac ‘sorts :: srest’ >> fs [CL_SumCtorsRun_def]
  >> Cases_on ‘j’ >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.direct_sum_ctor_typeWF  Verify_Inductives_DirectInv.lean:470 *)
Theorem CL_direct_sum_ctor_typeWF:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (nF:num) (FF:num) (sorts:CL_Level list).
    CL_SumCtorRun mode FF env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts ==>
    ~CL_Expr_hasFvar cvCa.type /\
    CL_Expr_allLevelParamsDefined cvCa.levelParams cvCa.type /\
    CL_Expr_constsResolve env cvCa.type /\
    CL_Expr_looseBVarsBounded 0 cvCa.type /\
    CL_LitShapeAt cvCa
Proof
  rw [CL_SumCtorRun_def] >>
  drule_then strip_assume_tac CL_checkConstantVal_typeWF >>
  simp [] >> metis_tac [CL_checkConstantVal_litShapeAt]
QED

(* Lean: ConLeche.envWF_cons_ctor  Verify_Inductives_DirectInv.lean:483 *)
Theorem CL_envWF_cons_ctor:
  !(env:CL_Env) (cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
    CL_EnvWF env ==>
    ~CL_Expr_hasFvar cv.type ==>
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type ==>
    CL_Expr_constsResolve env cv.type ==>
    CL_Expr_looseBVarsBounded 0 cv.type ==>
    CL_LitShapeAt cv ==>
    (?(us:CL_Level list). CL_Expr_getAppFn (CL_Expr_piResult cv.type) = CL_Expr_const TT us) ==>
    CL_EnvWF <| consts := (CL_ConstantInfo_ctorInfo cv nP nF TT :: env.consts) ; tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_EnvWF_cons >>
  simp [CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def] >>
  conj_tac
  >- (fs [CL_LitShapeAt_def] >> first_x_assum irule >>
      simp [CL_ConstantInfo_toConstantVal_def])
  >> irule CL_structConstWF >>
  simp [CL_ConstantInfo_toConstantVal_def] >>
  metis_tac [CL_Expr_constsResolve_mono]
QED

(* Lean: ConLeche.piResult_mkAppN_of_ne  Verify_Inductives_DirectInv.lean:494 *)
Theorem CL_piResult_mkAppN_of_ne:
  !(args:CL_Expr list) (f:CL_Expr).
    (!(b:CL_Expr) (c:CL_Expr). f <> CL_Expr_forallE b c) ==>
    CL_Expr_piResult (CL_Expr_mkAppN f args) = CL_Expr_mkAppN f args
Proof
  Induct >> simp [CL_Expr_mkAppN_def] >> rpt strip_tac
  >- (Cases_on ‘f’ >> gvs [CL_Expr_piResult_def])
  >> first_x_assum irule >> simp []
QED

Theorem direct_getAppFn_mkAppN[local]:
  !args f. CL_Expr_getAppFn (CL_Expr_mkAppN f args) = CL_Expr_getAppFn f
Proof
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.piResult_getAppFn_of_stripPis  Verify_Inductives_DirectInv.lean:503 *)
Theorem CL_piResult_getAppFn_of_stripPis:
  !(II:CL_Name) (us:CL_Level list) (n:num) (e:CL_Expr) (bs:CL_Expr list) (args:CL_Expr list).
    CL_Expr_stripPis n e = SOME (bs, CL_Expr_mkAppN (CL_Expr_const II us) args) ==>
    CL_Expr_getAppFn (CL_Expr_piResult e) = CL_Expr_const II us
Proof
  ntac 2 gen_tac >> Induct_on ‘n’ >> rpt gen_tac
  >- (simp [CL_Expr_stripPis_def] >> strip_tac >> gvs [] >>
      simp [CL_piResult_mkAppN_of_ne, direct_getAppFn_mkAppN, CL_Expr_getAppFn_def])
  >> Cases_on ‘e’ >> simp [CL_Expr_stripPis_def, CL_Expr_piResult_def]
  >> strip_tac >> rename1 ‘CL_Expr_stripPis n _ = SOME p’ >>
  PairCases_on ‘p’ >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.SumCtorRun.head  Verify_Inductives_DirectInv.lean:526 *)
Theorem CL_SumCtorRun_head:
  !(mode:CL_CheckMode) (env0:CL_Env) (env1:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (nF:num) (FF:num) (sorts:CL_Level list).
    CL_SumCtorRun mode FF env0 env1 TT lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts ==>
    (?(us:CL_Level list). CL_Expr_getAppFn (CL_Expr_piResult cvCa.type) = CL_Expr_const TT us)
Proof
  rw [CL_SumCtorRun_def] >> qexists_tac ‘MAP CL_Level_param lps’ >>
  metis_tac [CL_piResult_getAppFn_of_stripPis]
QED
