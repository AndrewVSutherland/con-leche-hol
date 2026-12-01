Theory CL3_Verify_BetaSpine_29
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT3_Kernel_Core CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_Mono_3 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferStep  Verify_BetaSpine.lean:1096 *)
Definition CL_inferStep_CheckM_def:
  (CL_inferStep_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (tf:CL_Expr)
    (a:CL_Expr) =
    CL_Except_bind (r.whnf depth tf) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE ty body =>
          CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
          CL_Except_bind (CL_defeqArg_CheckM r depth a ta ty) (\(r2:bool).
          let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiate1 body a 0)) in
          if r2 then
            xdo_jp ()
          else
            CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
            xdo_jp xr)))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))
End

Definition CL_inferStep_FueledM_def:
  (CL_inferStep_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (tf:CL_Expr)
    (a:CL_Expr) =
    CL_FueledM_bind (r.whnf depth tf)
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_forallE ty body =>
               CL_FueledM_bind (r.infer depth a)
                 (\(ta:CL_Expr).
                    CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta ty)
                      (\(r2:bool).
                         let xdo_jp = (\(xr:unit). CL_FueledM_pure (CL_Expr_instantiate1 body a 0)) in
                         if r2 then
                           xdo_jp ()
                         else
                           CL_FueledM_bind
                             (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "application type mismatch")))
                             (\(xr:unit). xdo_jp xr)))
         | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))
End

(* Lean: ConLeche.inferBody_app_pure  Verify_BetaSpine.lean:1107 *)
Theorem CL_inferBody_app_pure:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (depth:num) (f:CL_Expr) (a:CL_Expr).
    CL_inferBody_CheckM (CL_pureFns mode eager env FF) env depth (CL_Expr_app f a) =
      CL_Except_bind ((CL_pureFns mode eager env FF).infer depth f) (\(tf:CL_Expr).
      CL_inferStep_CheckM (CL_pureFns mode eager env FF) depth tf a)
Proof
  simp [CL_inferBody_CheckM_def, CL_inferStep_CheckM_def]
QED

(* Lean: ConLeche.inferSpine  Verify_BetaSpine.lean:1114 *)
Definition CL_inferSpine_CheckM_def:
  (CL_inferSpine_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    [] =
    CL_Except_ok (CL_Expr_instantiateList ty acc 0) /\
  (CL_inferSpine_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case ty of
       CL_Expr_forallE dom body =>
           CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
           CL_Except_bind (CL_defeqArg_CheckM r depth a ta (CL_Expr_instantiateList dom acc 0)) (\(r1:bool).
           let xdo_jp = (\(xr:unit). CL_inferSpine_CheckM r depth body (a :: acc) rest) in
           if r1 then
             xdo_jp ()
           else
             CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
             xdo_jp xr)))
     | (ty1:CL_Expr) =>
           CL_Except_bind (r.whnf depth (CL_Expr_instantiateList ty1 acc 0)) (\(r1:CL_Expr).
           case r1 of
             CL_Expr_forallE dom body =>
                 CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
                 CL_Except_bind (CL_defeqArg_CheckM r depth a ta dom) (\(r2:bool).
                 let xdo_jp = (\(xr:unit). CL_inferSpine_CheckM r depth body [a] rest) in
                 if r2 then
                   xdo_jp ()
                 else
                   CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
                   xdo_jp xr)))
           | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected"))))
End

Definition CL_inferSpine_FueledM_def:
  (CL_inferSpine_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    [] =
    CL_FueledM_pure (CL_Expr_instantiateList ty acc 0) /\
  (CL_inferSpine_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case ty of
       CL_Expr_forallE dom body =>
           CL_FueledM_bind (r.infer depth a)
             (\(ta:CL_Expr).
                CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta (CL_Expr_instantiateList dom acc 0))
                  (\(r1:bool).
                     let xdo_jp = (\(xr:unit). CL_inferSpine_FueledM r depth body (a :: acc) rest) in
                     if r1 then
                       xdo_jp ()
                     else
                       CL_FueledM_bind
                         (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "application type mismatch")))
                         (\(xr:unit). xdo_jp xr)))
     | (ty1:CL_Expr) =>
           CL_FueledM_bind (r.whnf depth (CL_Expr_instantiateList ty1 acc 0))
             (\(r1:CL_Expr).
                case r1 of
                  CL_Expr_forallE dom body =>
                      CL_FueledM_bind (r.infer depth a)
                        (\(ta:CL_Expr).
                           CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta dom)
                             (\(r2:bool).
                                let xdo_jp = (\(xr:unit). CL_inferSpine_FueledM r depth body [a] rest) in
                                if r2 then
                                  xdo_jp ()
                                else
                                  CL_FueledM_bind
                                    (CL_FueledM_throw
                                       (CL_CheckError_invalid (CL_Str "application type mismatch")))
                                    (\(xr:unit). xdo_jp xr)))
                | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected"))))
End

(* Lean: ConLeche.inferSpinePi  Verify_BetaSpine.lean:1136 *)
Definition CL_inferSpinePi_CheckM_def:
  (CL_inferSpinePi_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (dom:CL_Expr)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
    CL_Except_bind (CL_defeqArg_CheckM r depth a ta (CL_Expr_instantiateList dom acc 0)) (\(r1:bool).
    let xdo_jp = (\(xr:unit). CL_inferSpine_CheckM r depth body (a :: acc) rest) in
    if r1 then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
      xdo_jp xr)))
End

Definition CL_inferSpinePi_FueledM_def:
  (CL_inferSpinePi_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (dom:CL_Expr)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_FueledM_bind (r.infer depth a)
      (\(ta:CL_Expr).
         CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta (CL_Expr_instantiateList dom acc 0))
           (\(r1:bool).
              let xdo_jp = (\(xr:unit). CL_inferSpine_FueledM r depth body (a :: acc) rest) in
              if r1 then
                xdo_jp ()
              else
                CL_FueledM_bind
                  (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "application type mismatch")))
                  (\(xr:unit). xdo_jp xr)))
End

(* Lean: ConLeche.inferSpineWhnf  Verify_BetaSpine.lean:1145 *)
Definition CL_inferSpineWhnf_CheckM_def:
  (CL_inferSpineWhnf_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_Except_bind (r.whnf depth (CL_Expr_instantiateList ty acc 0)) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE dom body =>
          CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
          CL_Except_bind (CL_defeqArg_CheckM r depth a ta dom) (\(r2:bool).
          let xdo_jp = (\(xr:unit). CL_inferSpine_CheckM r depth body [a] rest) in
          if r2 then
            xdo_jp ()
          else
            CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
            xdo_jp xr)))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))
End

Definition CL_inferSpineWhnf_FueledM_def:
  (CL_inferSpineWhnf_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (ty:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_FueledM_bind (r.whnf depth (CL_Expr_instantiateList ty acc 0))
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_forallE dom body =>
               CL_FueledM_bind (r.infer depth a)
                 (\(ta:CL_Expr).
                    CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta dom)
                      (\(r2:bool).
                         let xdo_jp = (\(xr:unit). CL_inferSpine_FueledM r depth body [a] rest) in
                         if r2 then
                           xdo_jp ()
                         else
                           CL_FueledM_bind
                             (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "application type mismatch")))
                             (\(xr:unit). xdo_jp xr)))
         | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))
End

(* Lean: ConLeche.inferSpine_nil  Verify_BetaSpine.lean:1156 *)
Theorem CL_inferSpine_nil_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (ty:CL_Expr) (acc:CL_Expr list).
    CL_inferSpine_CheckM r depth ty acc [] = CL_Except_ok (CL_Expr_instantiateList ty acc 0)
Proof
  simp [CL_inferSpine_CheckM_def]
QED

(* Lean: ConLeche.inferSpine_pi  Verify_BetaSpine.lean:1161 *)
Theorem CL_inferSpine_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (dom:CL_Expr) (body:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
    CL_inferSpine_CheckM r depth (CL_Expr_forallE dom body) acc (a :: rest) =
      CL_inferSpinePi_CheckM r depth dom body acc a rest
Proof
  simp [CL_inferSpine_CheckM_def, CL_inferSpinePi_CheckM_def]
QED

(* Lean: ConLeche.inferSpine_ne_pi  Verify_BetaSpine.lean:1168 *)
Theorem CL_inferSpine_ne_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (depth:num) (ty:CL_Expr).
    (!(dom:CL_Expr) (body:CL_Expr). ty <> CL_Expr_forallE dom body) ==>
    (!(acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_inferSpine_CheckM r depth ty acc (a :: rest) = CL_inferSpineWhnf_CheckM r depth ty acc a rest)
Proof
  rpt gen_tac >> Cases_on `ty` >>
  simp [CL_inferSpine_CheckM_def, CL_inferSpineWhnf_CheckM_def]
QED

(* Lean: ConLeche.instList_forallE  Verify_BetaSpine.lean:1177 *)
Theorem CL_instList_forallE:
  !(dom:CL_Expr) (body:CL_Expr) (acc:CL_Expr list).
    CL_Expr_instantiateList (CL_Expr_forallE dom body) acc 0 =
      CL_Expr_forallE (CL_Expr_instantiateList dom acc 0) (CL_Expr_instantiateList body acc 1)
Proof
  simp [CL_Expr_instantiateList_def]
QED

Theorem infer_projections_at_f[local]:
  (CL_fueledFns mode eager env).infer d e FF =
    (CL_pureFns mode eager env FF).infer d e /\
  (CL_fueledFns mode eager env).whnf d e FF =
    (CL_pureFns mode eager env FF).whnf d e
Proof
  simp [CL_fueledFns_def, CL_inferTypeCore_def, CL_whnf_def]
QED

Theorem infer_apply_if[local]:
  (if b then f else g) x = if b then f x else g x
Proof
  Cases_on `b` >> simp []
QED

(* Lean: ConLeche.inferStep_atF  Verify_BetaSpine.lean:1189 *)
Theorem CL_inferStep_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tf:CL_Expr) (a:CL_Expr) (FF:num).
    CL_inferStep_FueledM (CL_fueledFns mode eager env) d tf a FF =
      CL_inferStep_CheckM (CL_pureFns mode eager env FF) d tf a
Proof
  rpt gen_tac >> simp [CL_inferStep_FueledM_def, CL_inferStep_CheckM_def,
        CL_FueledM_bind_def, infer_projections_at_f] >>
  AP_TERM_TAC >> REWRITE_TAC [FUN_EQ_THM] >>
  Q.X_GEN_TAC `w` >> Cases_on `w` >>
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_defeqArg_atF, infer_projections_at_f, infer_apply_if]
QED

(* Lean: ConLeche.inferSpine_atF  Verify_BetaSpine.lean:1195 *)
Theorem CL_inferSpine_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (FF:num).
    CL_inferSpine_FueledM (CL_fueledFns mode eager env) d ty acc xs FF =
      CL_inferSpine_CheckM (CL_pureFns mode eager env FF) d ty acc xs
Proof
  ntac 4 gen_tac >> Induct_on `xs` >-
    simp [CL_inferSpine_CheckM_def, CL_inferSpine_FueledM_def, CL_FueledM_pure_def] >>
  rpt gen_tac >> Cases_on `ty` >>
  simp [CL_inferSpine_CheckM_def, CL_inferSpine_FueledM_def,
        CL_FueledM_bind_def, CL_defeqArg_atF, infer_projections_at_f, infer_apply_if] >>
  AP_TERM_TAC >> REWRITE_TAC [FUN_EQ_THM] >>
  Q.X_GEN_TAC `w` >> Cases_on `w` >>
  simp [CL_FueledM_bind_def, CL_FueledM_throw_def,
        CL_defeqArg_atF, infer_projections_at_f, infer_apply_if]
QED

Theorem infer_primitives_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e) /\
  CL_FueledM_ok (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta ty)
Proof
  REWRITE_TAC [CL_FueledM_ok_def, CL_defeqArg_atF] >>
  simp [CL_fueledFns_def] >> rpt conj_tac >-
    metis_tac [CL_whnf_mono] >-
    metis_tac [CL_inferTypeCore_mono] >>
  metis_tac [CL_defeqArg_mono]
QED

Theorem infer_argument_ok[local]:
  CL_FueledM_ok k ==>
  CL_FueledM_ok
    (CL_FueledM_bind ((CL_fueledFns mode eager env).infer d a)
     (\ta. CL_FueledM_bind
       (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta ty)
       (\b. if b then k else CL_FueledM_bind (CL_FueledM_throw err) (\u:unit. k))))
Proof
  strip_tac >> irule CL_FueledM_ok_bind >> simp [infer_primitives_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [infer_primitives_ok] >>
  Q.X_GEN_TAC `b` >> Cases_on `b` >- simp [] >>
  simp [CL_FueledM_ok_def, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

Theorem infer_spine_fueled_ok[local]:
  !xs ty acc. CL_FueledM_ok (CL_inferSpine_FueledM (CL_fueledFns mode eager env) d ty acc xs)
Proof
  Induct_on `xs` >- simp [CL_inferSpine_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `ty` >> simp [CL_inferSpine_FueledM_def, infer_argument_ok] >>
  irule CL_FueledM_ok_bind >> simp [infer_primitives_ok] >>
  Q.X_GEN_TAC `w` >> Cases_on `w` >>
  simp [CL_FueledM_ok_throw, infer_argument_ok]
QED

Theorem infer_step_fueled_ok[local]:
  CL_FueledM_ok (CL_inferStep_FueledM (CL_fueledFns mode eager env) d tf a)
Proof
  simp [CL_inferStep_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [infer_primitives_ok] >>
  Q.X_GEN_TAC `w` >> Cases_on `w` >>
  simp [CL_FueledM_ok_throw, CL_FueledM_ok_pure, infer_argument_ok]
QED

(* Lean: ConLeche.inferSpine_mono  Verify_BetaSpine.lean:1243 *)
Theorem CL_inferSpine_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (acc:CL_Expr list) (ty:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(res:CL_Expr).
       CL_inferSpine_CheckM (CL_pureFns mode eager env FF) d ty acc xs = CL_Except_ok res ==>
       CL_inferSpine_CheckM (CL_pureFns mode eager env F') d ty acc xs = CL_Except_ok res)
Proof
  REWRITE_TAC [GSYM CL_inferSpine_atF] >>
  metis_tac [REWRITE_RULE [CL_FueledM_ok_def] infer_spine_fueled_ok]
QED

(* Lean: ConLeche.inferStep_mono  Verify_BetaSpine.lean:1250 *)
Theorem CL_inferStep_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tf:CL_Expr) (a:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(res:CL_Expr).
       CL_inferStep_CheckM (CL_pureFns mode eager env FF) d tf a = CL_Except_ok res ==>
       CL_inferStep_CheckM (CL_pureFns mode eager env F') d tf a = CL_Except_ok res)
Proof
  REWRITE_TAC [GSYM CL_inferStep_atF] >>
  metis_tac [REWRITE_RULE [CL_FueledM_ok_def] infer_step_fueled_ok]
QED

(* Lean: ConLeche.whnf_forallE  Verify_BetaSpine.lean:1257 *)
Theorem CL_whnf_forallE:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (t:CL_Expr) (b:CL_Expr).
    CL_whnf mode eager env (FF + 2) d (CL_Expr_forallE t b) = CL_Except_ok (CL_Expr_forallE t b)
Proof
  rpt gen_tac >> strip_assume_tac CL_whnfLoopFuel_succ >>
  `FF + 2 = (FF + 1) + 1` by simp [] >>
  qpat_x_assum `FF + 2 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  REWRITE_TAC [CL_whnf_succ, CL_whnfBody_CheckM_def] >>
  qpat_x_assum `CL_whnfLoopFuel = _`
    (fn th => ONCE_REWRITE_TAC [REWRITE_RULE [GSYM ADD1] th]) >>
  simp [Once CL_whnfLoop_CheckM_def, CL_whnfStep_CheckM_def] >>
  `(CL_pureFns mode eager env (FF + 1)).whnfCore F d (CL_Expr_forallE t b) =
     CL_Except_ok (CL_Expr_forallE t b)` by
    (mp_tac (Q.SPECL [`mode`,`eager`,`env`,`FF`,`d`,`CL_Expr_forallE t b`,`F`]
                    CL_whnfCore_succ) >>
     simp [CL_whnfCore_def, CL_whnfCoreBody_CheckM_def]) >>
  simp [CL_reduceNat_CheckM_def, CL_unfoldDefinition_def, CL_Expr_getAppFn_def,
        CL_Except_bind_simps]
QED
