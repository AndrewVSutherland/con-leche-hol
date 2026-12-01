Theory CL3_Verify_Cached_SimC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Error CLT3_Kernel_Env CLT3_Cached_StateC CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT3_Kernel_Expr CL_Kernel_Expr_1 CL_Kernel_Name_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_Level_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.HashMap.insert_backed  Verify_Cached_SimC.lean:183 *)
Theorem CL_Cached_HashMap_insert_backed:
  !(P:'KK -> 'V -> bool) (m:('KK |-> 'V)).
    (!(k:'KK) (v:'V). FLOOKUP m k = SOME v ==> P k v) ==>
    (!(i:'KK) (j:'V). P i j ==> (!(k:'KK) (v:'V). FLOOKUP (m |+ (i, j)) k = SOME v ==> P k v))
Proof
  rpt strip_tac >> Cases_on `i = k` >> gvs [FLOOKUP_UPDATE] >> res_tac
QED

(* Lean: ConLeche.Cached.RelC  Verify_Cached_SimC.lean:197 *)
Definition CL_Cached_RelC_def:
  (CL_Cached_RelC : CL_Expr -> CL_Expr -> bool) (v':CL_Expr) (v:CL_Expr) <=> v' = v
End

(* Lean: ConLeche.Cached.RelC.erase  Verify_Cached_SimC.lean:201 *)
Theorem CL_Cached_RelC_erase:
  !(v':CL_Expr) (v:CL_Expr). CL_Cached_RelC v' v ==> v' = v
Proof
  simp [CL_Cached_RelC_def]
QED

(* Lean: ConLeche.Cached.RelC.refl  Verify_Cached_SimC.lean:203 *)
Theorem CL_Cached_RelC_refl:
  !(x:CL_Expr). CL_Cached_RelC x x
Proof
  simp [CL_Cached_RelC_def]
QED

(* Lean: ConLeche.Cached.ModeMemosOK  Verify_Cached_SimC.lean:208 *)
Definition CL_Cached_ModeMemosOK_def:
  CL_Cached_ModeMemosOK (mode:CL_CheckMode) (eager:bool) (env:CL_Env) (mm:CL_Cached_ModeMemos) <=>
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP mm.whnfCoreC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnfCore mode eager env FF d k F = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP mm.whnfCoreCheapC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnfCore mode eager env FF d k T = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP mm.whnfC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnf mode eager env FF d k = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP mm.inferC k = SOME v ==>
       (?(FF:num).
          !(d:num). CL_Expr_wscopedB d k ==> CL_inferTypeCore mode eager env FF d k = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP mm.inferIOC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_inferTypeIO mode eager env FF d k = CL_Except_ok v)) /\
    (!(a:CL_Expr) (b:CL_Expr) (r:bool).
       FLOOKUP mm.defeqC (a, b) = SOME r ==>
       (?(FF:num).
          !(d:num).
            CL_Expr_wscopedB d a ==>
            CL_Expr_wscopedB d b ==>
            CL_isDefEqCore mode eager env FF d a b = CL_Except_ok r))
End

(* Lean: ConLeche.Cached.ModeMemosOK.empty  Verify_Cached_SimC.lean:232 *)
Theorem CL_Cached_ModeMemosOK_empty:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_Cached_ModeMemosOK mode eager env
      (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos)
Proof
  simp [CL_Cached_ModeMemosOK_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.Cached.CSOK  Verify_Cached_SimC.lean:236 *)
Definition CL_Cached_CSOK_def:
  CL_Cached_CSOK (mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) <=>
    (!(n:CL_Name) (us:CL_Level list) (i:CL_Expr).
       FLOOKUP s.constTyAt (n, us) = SOME i ==>
       (?(ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci /\
          CL_Cached_RelC i
            (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
               (CL_ConstantInfo_toConstantVal ci).type))) /\
    (!(n:CL_Name) (us:CL_Level list) (i:CL_Expr).
       FLOOKUP s.constValAt (n, us) = SOME i ==>
       (?(cv:CL_ConstantVal) (v:CL_Expr) (h:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v h) /\
          CL_Cached_RelC i (CL_Expr_instantiateLevelParams cv.levelParams us v))) /\
    (!(c:CL_Name) (j:CL_Name) (us:CL_Level list) (i:CL_Expr).
       FLOOKUP s.ruleBodyAt (c, (j, us)) = SOME i ==>
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rl:CL_RecRule).
          CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
          FIND (\(r':CL_RecRule). r'.ctor = j) rules = SOME rl /\
          CL_Cached_RelC i
            (CL_Expr_instantiateLevelParams cv.levelParams us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs)))) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP s.whnfCoreC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnfCore mode eager env FF d k F = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP s.whnfCoreCheapC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnfCore mode eager env FF d k T = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP s.whnfC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_whnf mode eager env FF d k = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP s.inferC k = SOME v ==>
       (?(FF:num).
          !(d:num). CL_Expr_wscopedB d k ==> CL_inferTypeCore mode eager env FF d k = CL_Except_ok v)) /\
    (!(k:CL_Expr) (v:CL_Expr).
       FLOOKUP s.inferIOC k = SOME v ==>
       (?(FF:num). !(d:num). CL_Expr_wscopedB d k ==> CL_inferTypeIO mode eager env FF d k = CL_Except_ok v)) /\
    (!(a:CL_Expr) (b:CL_Expr) (r:bool).
       FLOOKUP s.defeqC (a, b) = SOME r ==>
       (?(FF:num).
          !(d:num).
            CL_Expr_wscopedB d a ==>
            CL_Expr_wscopedB d b ==>
            CL_isDefEqCore mode eager env FF d a b = CL_Except_ok r)) /\
    (!(u:CL_Level) (v:CL_Level). FLOOKUP s.lsimpC u = SOME v ==> v = CL_Level_simplify u) /\
    (!(u:CL_Level) (b:bool). FLOOKUP s.lnzC u = SOME b ==> (b <=> CL_Level_isNonZero u)) /\
    (!(l:CL_Level) (r:CL_Level) (b:bool). FLOOKUP s.eqvC (l, r) = SOME b ==> CL_Level_isEquiv l r = SOME b) /\
    (!(k:CL_Expr) (vs:CL_Expr list) (d:num) (r:CL_Expr).
       FLOOKUP s.instC (k, (vs, d)) = SOME r ==> r = CL_Expr_instantiateList k vs d) /\
    CL_Cached_ModeMemosOK mode T env s.eagerMemos
End

(* Lean: ConLeche.Cached.CSOKF  Verify_Cached_SimC.lean:290 *)
Definition CL_Cached_CSOKF_def:
  CL_Cached_CSOKF (s:CL_Cached_CState) <=>
    (!(u:CL_Level) (v:CL_Level). FLOOKUP s.lsimpC u = SOME v ==> v = CL_Level_simplify u) /\
    (!(u:CL_Level) (b:bool). FLOOKUP s.lnzC u = SOME b ==> (b <=> CL_Level_isNonZero u)) /\
    (!(l:CL_Level) (r:CL_Level) (b:bool). FLOOKUP s.eqvC (l, r) = SOME b ==> CL_Level_isEquiv l r = SOME b)
End

(* Lean: ConLeche.Cached.CSOK.residue  Verify_Cached_SimC.lean:297 *)
Theorem CL_Cached_CSOK_residue:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==> CL_Cached_CSOKF s
Proof
  simp [CL_Cached_CSOK_def, CL_Cached_CSOKF_def]
QED

(* Lean: ConLeche.Cached.CSOKF.fresh  Verify_Cached_SimC.lean:301 *)
Theorem CL_Cached_CSOKF_fresh:
  !(maxNatSize:num).
    CL_Cached_CSOKF
      (<| constTyAt := FEMPTY ; constValAt := FEMPTY ; ruleBodyAt := FEMPTY ; whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY ; lsimpC := FEMPTY ; lnzC := FEMPTY ; eqvC := FEMPTY ; instC := FEMPTY ; eagerMemos := (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos) ; maxNatSize := maxNatSize |> : CL_Cached_CState)
Proof
  simp [CL_Cached_CSOKF_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.Cached.flushC_run  Verify_Cached_SimC.lean:311 *)
Theorem CL_Cached_flushC_run:
  !(s:CL_Cached_CState). CL_Cached_flushC s = CL_Except_ok ((), CL_Cached_CState_flushed s)
Proof
  simp [CL_Cached_flushC_def, CL_StateT_modify_apply]
QED

(* Lean: ConLeche.Cached.flushC_csok  Verify_Cached_SimC.lean:313 *)
Theorem CL_Cached_flushC_csok:
  !(mode:CL_CheckMode) (eager:bool) (env':CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOKF s ==> CL_Cached_CSOK mode eager env' (CL_Cached_CState_flushed s)
Proof
  simp [CL_Cached_CSOK_def, CL_Cached_CSOKF_def,
        CL_Cached_CState_flushed_def, FLOOKUP_EMPTY, CL_Cached_ModeMemosOK_empty]
QED

(* Lean: ConLeche.Cached.CSOKF.flushed  Verify_Cached_SimC.lean:321 *)
Theorem CL_Cached_CSOKF_flushed:
  !(s:CL_Cached_CState). CL_Cached_CSOKF s ==> CL_Cached_CSOKF (CL_Cached_CState_flushed s)
Proof
  simp [CL_Cached_CSOKF_def, CL_Cached_CState_flushed_def]
QED

(* Lean: ConLeche.Cached.SimC  Verify_Cached_SimC.lean:328 *)
Definition CL_Cached_SimC_def:
  (CL_Cached_SimC : CL_CheckMode -> bool -> CL_Env -> CL_Cached_CState -> ('beta -> 'alpha -> bool) -> (CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) -> (num -> (CL_CheckError, 'alpha) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (s0:CL_Cached_CState)
    (P:'beta -> 'alpha -> bool)
    (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except)
    (p:num -> (CL_CheckError, 'alpha) CL_Except) <=>
    !(v':'beta) (s':CL_Cached_CState).
      c s0 = CL_Except_ok (v', s') ==>
      CL_Cached_CSOK mode eager env s' /\ (?(v:'alpha). P v' v /\ (?(FF:num). p FF = CL_Except_ok v))
End

(* Lean: ConLeche.Cached.CEff  Verify_Cached_SimC.lean:335 *)
Definition CL_Cached_CEff_def:
  (CL_Cached_CEff : CL_CheckMode -> bool -> CL_Env -> CL_Cached_CState -> ('beta -> bool) -> (CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (s0:CL_Cached_CState)
    (Q:'beta -> bool)
    (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) <=>
    !(v':'beta) (s':CL_Cached_CState).
      c s0 = CL_Except_ok (v', s') ==> CL_Cached_CSOK mode eager env s' /\ Q v'
End

(* Lean: ConLeche.Cached.CSOK.modeMemos  Verify_Cached_SimC.lean:351 *)
Theorem CL_Cached_CSOK_modeMemos:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==> CL_Cached_ModeMemosOK mode eager env (CL_Cached_CState_modeMemos s)
Proof
  simp [CL_Cached_CSOK_def, CL_Cached_ModeMemosOK_def, CL_Cached_CState_modeMemos_def]
QED

(* Lean: ConLeche.Cached.CSOK.enterEager  Verify_Cached_SimC.lean:356 *)
Theorem CL_Cached_CSOK_enterEager:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    CL_Cached_CSOK mode T env (SND (CL_Cached_CState_enterEager eager s))
Proof
  gen_tac >> Cases_on `eager` >>
  simp [CL_Cached_CState_enterEager_def] >>
  simp [CL_Cached_CSOK_def, CL_Cached_ModeMemosOK_def, FLOOKUP_EMPTY]
QED

(* Lean: ConLeche.Cached.CSOK.leaveEager  Verify_Cached_SimC.lean:366 *)
Theorem CL_Cached_CSOK_leaveEager:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (s2:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Cached_CSOK mode T env s2 ==>
    CL_Cached_CSOK mode eager env
      (CL_Cached_CState_leaveEager s2 (FST (CL_Cached_CState_enterEager eager s0)))
Proof
  gen_tac >> Cases_on `eager` >>
  simp [CL_Cached_CState_enterEager_def, CL_Cached_CState_leaveEager_def] >>
  simp [CL_Cached_CSOK_def, CL_Cached_CState_modeMemos_def, CL_Cached_ModeMemosOK_def] >>
  rpt strip_tac >> res_tac
QED

(* Lean: ConLeche.Cached.SimC.eagerMemos  Verify_Cached_SimC.lean:379 *)
Theorem CL_Cached_SimC_eagerMemos:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (x:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok p ==>
    CL_Cached_CSOK mode eager env s0 ==>
    (!(s1:CL_Cached_CState). CL_Cached_CSOK mode T env s1 ==> CL_Cached_SimC mode T env s1 P x p) ==>
    CL_Cached_SimC mode eager env s0 P (CL_Cached_withEagerMemos eager x) p
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  `CL_Cached_CSOK mode T env (SND (CL_Cached_CState_enterEager eager s0))`
    by (irule CL_Cached_CSOK_enterEager >> asm_rewrite_tac []) >>
  `!s2. CL_Cached_CSOK mode T env s2 ==>
      CL_Cached_CSOK mode eager env
        (CL_Cached_CState_leaveEager s2 (FST (CL_Cached_CState_enterEager eager s0)))`
    by metis_tac [CL_Cached_CSOK_leaveEager] >>
  qpat_x_assum `!s1. _ ==> CL_Cached_SimC _ _ _ s1 _ _ _`
    (qspec_then `SND (CL_Cached_CState_enterEager eager s0)` mp_tac) >>
  Cases_on `CL_Cached_CState_enterEager eager s0` >>
  gvs [CL_Cached_SimC_def, CL_Cached_withEagerMemos_def, CL_StateT_bind_ok,
       CL_StateT_modifyGet_apply, CL_StateT_modify_apply, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Cached.SimC.congr_fueled  Verify_Cached_SimC.lean:405 *)
Theorem CL_Cached_SimC_congr_fueled:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState) (P:'beta -> 'alpha -> bool) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (p:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok p ==>
    (!(q:num -> (CL_CheckError, 'alpha) CL_Except).
       CL_FueledM_ok q ==>
       (!(FF:num). q FF = p FF) ==>
       CL_Cached_SimC mode eager env s0 P c p ==>
       CL_Cached_SimC mode eager env s0 P c q)
Proof
  simp [CL_Cached_SimC_def] >> metis_tac []
QED
