Theory CL3_Verify_BetaSpine_31
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_InferLemmas_1 CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Name CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferSpine_sound_rev  Verify_BetaSpine.lean:1410 *)
Theorem CL_inferSpine_sound_rev:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (rxs:CL_Expr list) (h:CL_Expr) (th:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_inferTypeCore mode eager env F0 d h = CL_Except_ok th ==>
    CL_inferSpine_CheckM (CL_pureFns mode eager env FF) d th [] (REVERSE rxs) = CL_Except_ok vres ==>
    (?(F':num). CL_inferTypeCore mode eager env F' d (CL_Expr_mkAppN h (REVERSE rxs)) = CL_Except_ok vres)
Proof
  qx_genl_tac [`mode`, `eager`, `env`, `d`] >> Induct_on `rxs`
  >- (simp [CL_inferSpine_nil_CheckM, CL_Expr_instantiateList_nil,
            CL_Expr_mkAppN_def] >> rw [] >> qexists_tac `F0` >> simp [])
  >> qx_genl_tac [`a`,`h`,`th`,`vres`,`F0`,`FF`] >> strip_tac
  >> simp [REVERSE_DEF] >> strip_tac
  >> drule CL_inferSpine_snoc
  >> disch_then (qx_choosel_then [`f1`,`w`] strip_assume_tac)
  >> first_x_assum (qspecl_then [`h`, `th`, `w`, `F0`, `f1`] mp_tac)
  >> simp [] >> disch_then (qx_choose_then `f2` assume_tac)
  >> qexists_tac `MAX f2 f1 + 1`
  >> simp [CL_Expr_mkAppN_append_one, CL_inferTypeCore_succ,
           CL_inferBody_app_pure, CL_infer_def, CL_Except_bind_ok]
  >> qexists_tac `w`
  >> conj_tac
  >- (qspecl_then [`mode`,`eager`,`env`,`f2`,`MAX f2 f1`] mp_tac CL_inferTypeCore_mono
      >> simp [MAX_LE]
      >> disch_then (qspecl_then [`d`,`CL_Expr_mkAppN h (REVERSE rxs)`,`w`] mp_tac)
      >> simp [])
  >> qspecl_then [`mode`,`eager`,`env`,`d`,`w`,`a`,`f1`,`MAX f2 f1`]
       mp_tac CL_inferStep_mono
  >> simp [MAX_LE] >> disch_then (qspec_then `vres` mp_tac) >> simp []
QED

(* Lean: ConLeche.inferSpine_sound  Verify_BetaSpine.lean:1432 *)
Theorem CL_inferSpine_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (h:CL_Expr) (th:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_inferTypeCore mode eager env F0 d h = CL_Except_ok th ==>
    CL_inferSpine_CheckM (CL_pureFns mode eager env FF) d th [] xs = CL_Except_ok vres ==>
    (?(F':num). CL_inferTypeCore mode eager env F' d (CL_Expr_mkAppN h xs) = CL_Except_ok vres)
Proof
  rpt strip_tac
  >> mp_tac (Q.SPECL [`mode`,`eager`,`env`,`d`,`REVERSE xs`,
                     `h`,`th`,`vres`,`F0`,`FF`] CL_inferSpine_sound_rev)
  >> simp []
QED

(* Lean: ConLeche.inferSpine_sound_body  Verify_BetaSpine.lean:1444 *)
Theorem CL_inferSpine_sound_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fx:CL_Expr) (ax:CL_Expr) (vres:CL_Expr) (FF:num).
    CL_FueledM_bind ((CL_fueledFns mode eager env).infer d (CL_Expr_getAppFn (CL_Expr_app fx ax))) (\(tf:CL_Expr). CL_inferSpine_FueledM (CL_fueledFns mode eager env) d tf [] (CL_Expr_getAppArgs (CL_Expr_app fx ax)))
      FF =
      CL_Except_ok vres ==>
    (?(F':num).
       CL_inferBody_FueledM (CL_fueledFns mode eager env) env d (CL_Expr_app fx ax) F' = CL_Except_ok vres)
Proof
  rpt gen_tac
  >> simp [CL_FueledM_bind_def, CL_Except_bind_ok, CL_inferSpine_atF,
           CL_inferBody_atF]
  >> rw [CL_fueledFns_def]
  >> drule_all CL_inferSpine_sound
  >> simp [CL_Expr_mkAppN_getApp]
  >> strip_tac
  >> Cases_on `F'` >> fs [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_succ]
  >> metis_tac []
QED

(* Lean: ConLeche.inferStepIO  Verify_BetaSpine.lean:1482 *)
Definition CL_inferStepIO_CheckM_def:
  (CL_inferStepIO_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (tf:CL_Expr)
    (a:CL_Expr) =
    CL_Except_bind (r.whnf depth tf) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE _ body => CL_Except_ok (CL_Expr_instantiate1 body a 0)
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))
End

Definition CL_inferStepIO_FueledM_def:
  (CL_inferStepIO_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (tf:CL_Expr)
    (a:CL_Expr) =
    CL_FueledM_bind (r.whnf depth tf)
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_forallE _ body => CL_FueledM_pure (CL_Expr_instantiate1 body a 0)
         | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))
End

(* Lean: ConLeche.inferSpineIO  Verify_BetaSpine.lean:1490 *)
Definition CL_inferSpineIO_CheckM_def:
  (CL_inferSpineIO_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    [] =
    CL_Except_ok (CL_Expr_instantiateList ty acc 0) /\
  (CL_inferSpineIO_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case ty of
       CL_Expr_forallE _ body => CL_inferSpineIO_CheckM r depth body (a :: acc) rest
     | (ty1:CL_Expr) =>
           CL_Except_bind (r.whnf depth (CL_Expr_instantiateList ty1 acc 0)) (\(r1:CL_Expr).
           case r1 of
             CL_Expr_forallE _ body => CL_inferSpineIO_CheckM r depth body [a] rest
           | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected"))))
End

Definition CL_inferSpineIO_FueledM_def:
  (CL_inferSpineIO_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    [] =
    CL_FueledM_pure (CL_Expr_instantiateList ty acc 0) /\
  (CL_inferSpineIO_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case ty of
       CL_Expr_forallE _ body => CL_inferSpineIO_FueledM r depth body (a :: acc) rest
     | (ty1:CL_Expr) =>
           CL_FueledM_bind (r.whnf depth (CL_Expr_instantiateList ty1 acc 0))
             (\(r1:CL_Expr).
                case r1 of
                  CL_Expr_forallE _ body => CL_inferSpineIO_FueledM r depth body [a] rest
                | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected"))))
End

(* Lean: ConLeche.inferSpineIOPi  Verify_BetaSpine.lean:1503 *)
Definition CL_inferSpineIOPi_CheckM_def:
  (CL_inferSpineIOPi_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_inferSpineIO_CheckM r depth body (a :: acc) rest
End

Definition CL_inferSpineIOPi_FueledM_def:
  (CL_inferSpineIOPi_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_inferSpineIO_FueledM r depth body (a :: acc) rest
End

(* Lean: ConLeche.inferSpineIOWhnf  Verify_BetaSpine.lean:1509 *)
Definition CL_inferSpineIOWhnf_CheckM_def:
  (CL_inferSpineIOWhnf_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_Except_bind (r.whnf depth (CL_Expr_instantiateList ty acc 0)) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE _ body => CL_inferSpineIO_CheckM r depth body [a] rest
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))
End

Definition CL_inferSpineIOWhnf_FueledM_def:
  (CL_inferSpineIOWhnf_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_FueledM_bind (r.whnf depth (CL_Expr_instantiateList ty acc 0))
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_forallE _ body => CL_inferSpineIO_FueledM r depth body [a] rest
         | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))
End

(* Lean: ConLeche.inferSpineIO_nil  Verify_BetaSpine.lean:1517 *)
Theorem CL_inferSpineIO_nil_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (ty:CL_Expr) (acc:CL_Expr list).
    CL_inferSpineIO_CheckM r depth ty acc [] = CL_Except_ok (CL_Expr_instantiateList ty acc 0)
Proof
  simp [CL_inferSpineIO_CheckM_def]
QED

(* Lean: ConLeche.inferSpineIO_pi  Verify_BetaSpine.lean:1522 *)
Theorem CL_inferSpineIO_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (dom:CL_Expr) (body:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
    CL_inferSpineIO_CheckM r depth (CL_Expr_forallE dom body) acc (a :: rest) =
      CL_inferSpineIOPi_CheckM r depth body acc a rest
Proof
  simp [CL_inferSpineIO_CheckM_def, CL_inferSpineIOPi_CheckM_def]
QED

(* Lean: ConLeche.inferSpineIO_ne_pi  Verify_BetaSpine.lean:1529 *)
Theorem CL_inferSpineIO_ne_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (ty:CL_Expr).
    (!(dom:CL_Expr) (body:CL_Expr). ty <> CL_Expr_forallE dom body) ==>
    (!(acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_inferSpineIO_CheckM r depth ty acc (a :: rest) = CL_inferSpineIOWhnf_CheckM r depth ty acc a rest)
Proof
  rpt gen_tac >> Cases_on `ty`
  >> simp [CL_inferSpineIO_CheckM_def, CL_inferSpineIOWhnf_CheckM_def]
QED

Triviality io_whnf_atF:
  (CL_fueledFns mode eager env).whnf d ty FF =
  (CL_pureFns mode eager env FF).whnf d ty
Proof
  simp [CL_fueledFns_def, CL_whnf_def]
QED

(* Lean: ConLeche.inferStepIO_atF  Verify_BetaSpine.lean:1545 *)
Theorem CL_inferStepIO_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tf:CL_Expr) (a:CL_Expr) (FF:num).
    CL_inferStepIO_FueledM (CL_fueledFns mode eager env) d tf a FF =
      CL_inferStepIO_CheckM (CL_pureFns mode eager env FF) d tf a
Proof
  simp [CL_inferStepIO_FueledM_def, CL_inferStepIO_CheckM_def,
        CL_FueledM_bind_def, io_whnf_atF]
  >> rpt gen_tac >> AP_TERM_TAC >> simp [FUN_EQ_THM]
  >> qx_gen_tac `w` >> Cases_on `w` >> simp [CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.inferSpineIO_atF  Verify_BetaSpine.lean:1551 *)
Theorem CL_inferSpineIO_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (FF:num).
    CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d ty acc xs FF =
      CL_inferSpineIO_CheckM (CL_pureFns mode eager env FF) d ty acc xs
Proof
  qx_genl_tac [`mode`,`eager`,`env`,`d`] >> Induct_on `xs`
  >- simp [CL_inferSpineIO_FueledM_def, CL_inferSpineIO_CheckM_def,
           CL_FueledM_pure_def]
  >> gen_tac >> qx_genl_tac [`ty`,`acc`,`FF`] >> Cases_on `ty`
  >> simp [CL_inferSpineIO_FueledM_def, CL_inferSpineIO_CheckM_def,
           CL_FueledM_bind_def, io_whnf_atF]
  >> AP_TERM_TAC >> simp [FUN_EQ_THM] >> qx_gen_tac `w`
  >> Cases_on `w` >> simp [CL_FueledM_throw_def]
QED

Triviality io_whnf_fueled_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d ty)
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def]
  >> rpt strip_tac
  >> qspecl_then [`mode`,`eager`,`env`,`f`,`f'`] mp_tac CL_whnf_mono
  >> simp [] >> disch_then (qspecl_then [`d`,`ty`,`v`] mp_tac) >> simp []
QED

Triviality io_spine_fueled_ok:
  !xs ty acc. CL_FueledM_ok
    (CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d ty acc xs)
Proof
  Induct_on `xs`
  >- simp [CL_inferSpineIO_FueledM_def, CL_FueledM_ok_pure]
  >> gen_tac >> qx_genl_tac [`ty`,`acc`] >> Cases_on `ty`
  >> simp [CL_inferSpineIO_FueledM_def]
  >> irule CL_FueledM_ok_bind >> simp [io_whnf_fueled_ok]
  >> qx_gen_tac `w` >> Cases_on `w` >> simp [CL_FueledM_ok_throw]
QED

Triviality io_step_fueled_ok:
  CL_FueledM_ok (CL_inferStepIO_FueledM (CL_fueledFns mode eager env) d ty a)
Proof
  simp [CL_inferStepIO_FueledM_def]
  >> irule CL_FueledM_ok_bind >> simp [io_whnf_fueled_ok]
  >> qx_gen_tac `w` >> Cases_on `w`
  >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

(* Lean: ConLeche.inferSpineIO_mono  Verify_BetaSpine.lean:1573 *)
Theorem CL_inferSpineIO_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (acc:CL_Expr list) (ty:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(res:CL_Expr).
       CL_inferSpineIO_CheckM (CL_pureFns mode eager env FF) d ty acc xs = CL_Except_ok res ==>
       CL_inferSpineIO_CheckM (CL_pureFns mode eager env F') d ty acc xs = CL_Except_ok res)
Proof
  rpt strip_tac
  >> mp_tac (Q.SPECL [`xs`,`ty`,`acc`] io_spine_fueled_ok)
  >> simp [CL_FueledM_ok_def, CL_inferSpineIO_atF]
  >> disch_then (qspecl_then [`FF`,`F'`,`res`] mp_tac) >> simp []
QED

(* Lean: ConLeche.inferStepIO_mono  Verify_BetaSpine.lean:1580 *)
Theorem CL_inferStepIO_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tf:CL_Expr) (a:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(res:CL_Expr).
       CL_inferStepIO_CheckM (CL_pureFns mode eager env FF) d tf a = CL_Except_ok res ==>
       CL_inferStepIO_CheckM (CL_pureFns mode eager env F') d tf a = CL_Except_ok res)
Proof
  rpt strip_tac
  >> mp_tac (Q.INST [`ty` |-> `tf`] io_step_fueled_ok)
  >> simp [CL_FueledM_ok_def, CL_inferStepIO_atF]
  >> disch_then (qspecl_then [`FF`,`F'`,`res`] mp_tac) >> simp []
QED

(* Lean: ConLeche.inferBodyIO_app_pure  Verify_BetaSpine.lean:1587 *)
Theorem CL_inferBodyIO_app_pure:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (depth:num) (f:CL_Expr) (a:CL_Expr).
    CL_inferBodyIO_CheckM (CL_CoreFns_ioView_CheckM (CL_pureFns mode eager env FF)) env depth
      (CL_Expr_app f a) =
      CL_Except_bind ((CL_pureFns mode eager env FF).inferIO depth f) (\(tf:CL_Expr).
      CL_inferStepIO_CheckM (CL_CoreFns_ioView_CheckM (CL_pureFns mode eager env FF)) depth tf a)
Proof
  simp [CL_inferBodyIO_CheckM_def, CL_inferStepIO_CheckM_def,
        CL_CoreFns_ioView_CheckM_def]
QED

(* Lean: ConLeche.inferStepIO_ioView  Verify_BetaSpine.lean:1596 *)
Theorem CL_inferStepIO_ioView:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (tf:CL_Expr) (a:CL_Expr).
    CL_inferStepIO_CheckM (CL_CoreFns_ioView_CheckM (CL_pureFns mode eager env FF)) d tf a =
      CL_inferStepIO_CheckM (CL_pureFns mode eager env FF) d tf a
Proof
  simp [CL_inferStepIO_CheckM_def, CL_CoreFns_ioView_CheckM_def]
QED
