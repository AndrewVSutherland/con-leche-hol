Theory CL3_Verify_BinderLoop_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT3_Kernel_Error CLT_Kernel_Name CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_CoreDefs
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferLamsOut  Verify_BinderLoop.lean:51 *)
Definition CL_inferLamsOut_CheckM_def:
  (CL_inferLamsOut_CheckM : num -> CL_Expr list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    []
    _
    (cur:CL_Expr) =
    CL_Except_ok cur /\
  (CL_inferLamsOut_CheckM : num -> CL_Expr list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    ((tyo:CL_Expr) :: (rest:CL_Expr list))
    (j:num)
    (cur:CL_Expr) =
    CL_inferLamsOut_CheckM d rest (j - 1) (CL_Expr_forallE (CL_Expr_abstractRange tyo d j 0) cur)
End

Definition CL_inferLamsOut_FueledM_def:
  (CL_inferLamsOut_FueledM : num -> CL_Expr list -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    []
    _
    (cur:CL_Expr) =
    CL_FueledM_pure cur /\
  (CL_inferLamsOut_FueledM : num -> CL_Expr list -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    ((tyo:CL_Expr) :: (rest:CL_Expr list))
    (j:num)
    (cur:CL_Expr) =
    CL_inferLamsOut_FueledM d rest (j - 1) (CL_Expr_forallE (CL_Expr_abstractRange tyo d j 0) cur)
End

(* Lean: ConLeche.inferLamsLeaf  Verify_BinderLoop.lean:58 *)
Definition CL_inferLamsLeaf_CheckM_def:
  (CL_inferLamsLeaf_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    CL_Except_bind (r.infer (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
    CL_inferLamsOut_CheckM d stk (k - 1) (CL_Expr_abstractRange bt d k 0))
End

Definition CL_inferLamsLeaf_FueledM_def:
  (CL_inferLamsLeaf_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    CL_FueledM_bind (r.infer (d + k) (CL_Expr_instantiateList t fvs 0))
      (\(bt:CL_Expr). CL_inferLamsOut_FueledM d stk (k - 1) (CL_Expr_abstractRange bt d k 0))
End

(* Lean: ConLeche.inferLams  Verify_BinderLoop.lean:66 *)
Definition CL_inferLams_CheckM_def:
  (CL_inferLams_CheckM : CL_CoreFns_CheckM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    (SUC (fuel:num))
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    (case t of
       CL_Expr_lam ty body =>
           (let tyo = CL_Expr_instantiateList ty fvs 0 in
            CL_Except_bind (r.infer (d + k) tyo) (\(tty:CL_Expr).
            CL_Except_bind (r.whnf (d + k) tty) (\(r1:CL_Expr).
            case r1 of
              CL_Expr_sort _ =>
                  CL_inferLams_CheckM r d fuel body (k + 1) (CL_Expr_fvar (d + k) tyo :: fvs) (tyo :: stk)
            | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))))
     | (t1:CL_Expr) => CL_inferLamsLeaf_CheckM r d t1 k fvs stk) /\
  (CL_inferLams_CheckM : CL_CoreFns_CheckM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    0
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    CL_inferLamsLeaf_CheckM r d t k fvs stk
End

Definition CL_inferLams_FueledM_def:
  (CL_inferLams_FueledM : CL_CoreFns_FueledM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    (SUC (fuel:num))
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    (case t of
       CL_Expr_lam ty body =>
           (let tyo = CL_Expr_instantiateList ty fvs 0 in
            CL_FueledM_bind (r.infer (d + k) tyo)
              (\(tty:CL_Expr).
                 CL_FueledM_bind (r.whnf (d + k) tty)
                   (\(r1:CL_Expr).
                      case r1 of
                        CL_Expr_sort _ =>
                            CL_inferLams_FueledM r d fuel body (k + 1) (CL_Expr_fvar (d + k) tyo :: fvs)
                              (tyo :: stk)
                      | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
     | (t1:CL_Expr) => CL_inferLamsLeaf_FueledM r d t1 k fvs stk) /\
  (CL_inferLams_FueledM : CL_CoreFns_FueledM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    0
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Expr list) =
    CL_inferLamsLeaf_FueledM r d t k fvs stk
End

(* Lean: ConLeche.inferPisOut  Verify_BinderLoop.lean:82 *)
Definition CL_inferPisOut_CheckM_def:
  (CL_inferPisOut_CheckM : CL_Level list -> CL_Level -> (CL_CheckError, CL_Level) CL_Except) [] (v:CL_Level) =
    CL_Except_ok v /\
  (CL_inferPisOut_CheckM : CL_Level list -> CL_Level -> (CL_CheckError, CL_Level) CL_Except)
    ((u:CL_Level) :: (rest:CL_Level list))
    (v:CL_Level) =
    CL_inferPisOut_CheckM rest (CL_Level_imax u v)
End

Definition CL_inferPisOut_FueledM_def:
  (CL_inferPisOut_FueledM : CL_Level list -> CL_Level -> num -> (CL_CheckError, CL_Level) CL_Except) []
    (v:CL_Level) =
    CL_FueledM_pure v /\
  (CL_inferPisOut_FueledM : CL_Level list -> CL_Level -> num -> (CL_CheckError, CL_Level) CL_Except)
    ((u:CL_Level) :: (rest:CL_Level list))
    (v:CL_Level) =
    CL_inferPisOut_FueledM rest (CL_Level_imax u v)
End

(* Lean: ConLeche.inferPisLeaf  Verify_BinderLoop.lean:87 *)
Definition CL_inferPisLeaf_CheckM_def:
  (CL_inferPisLeaf_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    CL_Except_bind (r.infer (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
    CL_Except_bind (r.whnf (d + k) bt) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_sort v =>
          CL_Except_bind (CL_inferPisOut_CheckM stk v) (\(iv:CL_Level). CL_Except_ok (CL_Expr_sort iv))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

Definition CL_inferPisLeaf_FueledM_def:
  (CL_inferPisLeaf_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    CL_FueledM_bind (r.infer (d + k) (CL_Expr_instantiateList t fvs 0))
      (\(bt:CL_Expr).
         CL_FueledM_bind (r.whnf (d + k) bt)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_sort v =>
                    CL_FueledM_bind (CL_inferPisOut_FueledM stk v)
                      (\(iv:CL_Level). CL_FueledM_pure (CL_Expr_sort iv))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

(* Lean: ConLeche.inferPis  Verify_BinderLoop.lean:98 *)
Definition CL_inferPis_CheckM_def:
  (CL_inferPis_CheckM : CL_CoreFns_CheckM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    (SUC (fuel:num))
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    (case t of
       CL_Expr_forallE ty body =>
           (let tyo = CL_Expr_instantiateList ty fvs 0 in
            CL_Except_bind (r.infer (d + k) tyo) (\(tty:CL_Expr).
            CL_Except_bind (r.whnf (d + k) tty) (\(r1:CL_Expr).
            case r1 of
              CL_Expr_sort u =>
                  CL_inferPis_CheckM r d fuel body (k + 1) (CL_Expr_fvar (d + k) tyo :: fvs) (u :: stk)
            | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))))
     | (t1:CL_Expr) => CL_inferPisLeaf_CheckM r d t1 k fvs stk) /\
  (CL_inferPis_CheckM : CL_CoreFns_CheckM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (d:num)
    0
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    CL_inferPisLeaf_CheckM r d t k fvs stk
End

Definition CL_inferPis_FueledM_def:
  (CL_inferPis_FueledM : CL_CoreFns_FueledM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    (SUC (fuel:num))
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    (case t of
       CL_Expr_forallE ty body =>
           (let tyo = CL_Expr_instantiateList ty fvs 0 in
            CL_FueledM_bind (r.infer (d + k) tyo)
              (\(tty:CL_Expr).
                 CL_FueledM_bind (r.whnf (d + k) tty)
                   (\(r1:CL_Expr).
                      case r1 of
                        CL_Expr_sort u =>
                            CL_inferPis_FueledM r d fuel body (k + 1) (CL_Expr_fvar (d + k) tyo :: fvs)
                              (u :: stk)
                      | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
     | (t1:CL_Expr) => CL_inferPisLeaf_FueledM r d t1 k fvs stk) /\
  (CL_inferPis_FueledM : CL_CoreFns_FueledM -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (d:num)
    0
    (t:CL_Expr)
    (k:num)
    (fvs:CL_Expr list)
    (stk:CL_Level list) =
    CL_inferPisLeaf_FueledM r d t k fvs stk
End

(* Lean: ConLeche.inferLamsWrap  Verify_BinderLoop.lean:116 *)
Definition CL_inferLamsWrap_CheckM_def:
  (CL_inferLamsWrap_CheckM : num -> CL_Expr list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    []
    _
    (bt:CL_Expr) =
    CL_Except_ok bt /\
  (CL_inferLamsWrap_CheckM : num -> CL_Expr list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    ((tyo:CL_Expr) :: (rest:CL_Expr list))
    (j:num)
    (bt:CL_Expr) =
    CL_inferLamsWrap_CheckM d rest (j - 1) (CL_Expr_forallE tyo (CL_Expr_abstract1 bt (d + j) 0))
End

(* Lean: ConLeche.inferPisWrap  Verify_BinderLoop.lean:125 *)
Definition CL_inferPisWrap_CheckM_def:
  (CL_inferPisWrap_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Level list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (d:num)
    []
    _
    (bt:CL_Expr) =
    CL_Except_ok bt /\
  (CL_inferPisWrap_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Level list -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (d:num)
    ((u:CL_Level) :: (rest:CL_Level list))
    (j:num)
    (bt:CL_Expr) =
    CL_Except_bind (CL_ensureSort_CheckM r env (d + j + 1) bt) (\(v:CL_Level).
    CL_inferPisWrap_CheckM r env d rest (j - 1) (CL_Expr_sort (CL_Level_imax u v)))
End

(* Lean: ConLeche.inferLams_zero  Verify_BinderLoop.lean:142 *)
Theorem CL_inferLams_zero_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list).
    CL_inferLams_CheckM r d 0 t k fvs stk = CL_inferLamsLeaf_CheckM r d t k fvs stk
Proof
  simp [Once CL_inferLams_CheckM_def]
QED

(* Lean: ConLeche.inferLams_succ_lam  Verify_BinderLoop.lean:147 *)
Theorem CL_inferLams_succ_lam_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (fuel:num) (ty:CL_Expr) (body:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list).
    CL_inferLams_CheckM r d (fuel + 1) (CL_Expr_lam ty body) k fvs stk =
      CL_Except_bind (r.infer (d + k) (CL_Expr_instantiateList ty fvs 0)) (\(tty:CL_Expr).
      CL_Except_bind (r.whnf (d + k) tty) (\(r1:CL_Expr).
      case r1 of
        CL_Expr_sort _ =>
            CL_inferLams_CheckM r d fuel body (k + 1)
              (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs)
              (CL_Expr_instantiateList ty fvs 0 :: stk)
      | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
Proof
  simp [GSYM ADD1, Once CL_inferLams_CheckM_def]
QED

(* Lean: ConLeche.inferLams_succ_ne_lam  Verify_BinderLoop.lean:160 *)
Theorem CL_inferLams_succ_ne_lam_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (fuel:num) (t:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). t <> CL_Expr_lam ty body) ==>
    (!(k:num) (fvs:CL_Expr list) (stk:CL_Expr list).
       CL_inferLams_CheckM r d (fuel + 1) t k fvs stk = CL_inferLamsLeaf_CheckM r d t k fvs stk)
Proof
  rpt gen_tac >> Cases_on `t` >> simp [GSYM ADD1, Once CL_inferLams_CheckM_def]
QED

(* Lean: ConLeche.inferPis_zero  Verify_BinderLoop.lean:169 *)
Theorem CL_inferPis_zero_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list).
    CL_inferPis_CheckM r d 0 t k fvs stk = CL_inferPisLeaf_CheckM r d t k fvs stk
Proof
  simp [Once CL_inferPis_CheckM_def]
QED

(* Lean: ConLeche.inferPis_succ_pi  Verify_BinderLoop.lean:174 *)
Theorem CL_inferPis_succ_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (fuel:num) (ty:CL_Expr) (body:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list).
    CL_inferPis_CheckM r d (fuel + 1) (CL_Expr_forallE ty body) k fvs stk =
      CL_Except_bind (r.infer (d + k) (CL_Expr_instantiateList ty fvs 0)) (\(tty:CL_Expr).
      CL_Except_bind (r.whnf (d + k) tty) (\(r1:CL_Expr).
      case r1 of
        CL_Expr_sort u =>
            CL_inferPis_CheckM r d fuel body (k + 1)
              (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs)
              (u :: stk)
      | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
Proof
  simp [GSYM ADD1, Once CL_inferPis_CheckM_def]
QED

(* Lean: ConLeche.inferPis_succ_ne_pi  Verify_BinderLoop.lean:187 *)
Theorem CL_inferPis_succ_ne_pi_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (fuel:num) (t:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). t <> CL_Expr_forallE ty body) ==>
    (!(k:num) (fvs:CL_Expr list) (stk:CL_Level list).
       CL_inferPis_CheckM r d (fuel + 1) t k fvs stk = CL_inferPisLeaf_CheckM r d t k fvs stk)
Proof
  rpt gen_tac >> Cases_on `t` >> simp [GSYM ADD1, Once CL_inferPis_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCore_forallE_eq  Verify_BinderLoop.lean:199 *)
Theorem CL_inferTypeCore_forallE_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (ty:CL_Expr) (body:CL_Expr).
    CL_inferTypeCore mode eager env (FF + 1) d (CL_Expr_forallE ty body) =
      CL_Except_bind (CL_inferTypeCore mode eager env FF d ty) (\(tty:CL_Expr).
      CL_Except_bind (CL_whnf mode eager env FF d tty) (\(w:CL_Expr).
      case w of
        CL_Expr_sort u =>
            CL_Except_bind (CL_inferTypeCore mode eager env FF (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)) (\(bt:CL_Expr).
            CL_Except_bind (CL_ensureSortCore mode eager env FF (d + 1) bt) (\(v:CL_Level).
            CL_Except_ok (CL_Expr_sort (CL_Level_imax u v))))
      | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
Proof
  simp [GSYM ADD1, CL_inferTypeCore_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_ensureSortCore_def,
        CL_pureFns_def, Once CL_coreKnot_CheckM_def, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCore_lam_eq  Verify_BinderLoop.lean:212 *)
Theorem CL_inferTypeCore_lam_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (ty:CL_Expr) (body:CL_Expr).
    CL_inferTypeCore mode eager env (FF + 1) d (CL_Expr_lam ty body) =
      CL_Except_bind (CL_inferTypeCore mode eager env FF d ty) (\(tty:CL_Expr).
      CL_Except_bind (CL_whnf mode eager env FF d tty) (\(w:CL_Expr).
      case w of
        CL_Expr_sort _ =>
            CL_Except_bind (CL_inferTypeCore mode eager env FF (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)) (\(bt:CL_Expr).
            CL_Except_ok (CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0)))
      | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
Proof
  simp [GSYM ADD1, CL_inferTypeCore_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def,
        CL_pureFns_def, Once CL_coreKnot_CheckM_def, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.ensureSortCore_eq  Verify_BinderLoop.lean:224 *)
Theorem CL_ensureSortCore_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (e:CL_Expr).
    CL_ensureSortCore mode eager env FF d e =
      CL_Except_bind (CL_whnf mode eager env FF d e) (\(w:CL_Expr).
      case w of
        CL_Expr_sort u => CL_Except_ok u
      | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))
Proof
  simp [CL_ensureSortCore_def, CL_ensureSort_CheckM_def, CL3_Kernel_TypeChecker_1Theory.CL_whnf_def]
QED

(* Lean: ConLeche.bind_okB  Verify_BinderLoop.lean:231 *)
Theorem CL_bind_okB:
  !(x:(CL_CheckError, 'alpha) CL_Except) (g:'alpha -> (CL_CheckError, 'beta) CL_Except) (res:'beta).
    CL_Except_bind x g = CL_Except_ok res ==> (?(a:'alpha). x = CL_Except_ok a /\ g a = CL_Except_ok res)
Proof
  simp [CL_Except_bind_ok]
QED

(* Lean: ConLeche.okB_bind  Verify_BinderLoop.lean:238 *)
Theorem CL_okB_bind:
  !(a:'alpha) (g:'alpha -> (CL_CheckError, 'beta) CL_Except). CL_Except_bind (CL_Except_ok a) g = g a
Proof
  simp [CL_Except_bind_simps]
QED

(* Lean: ConLeche.whnf_sort  Verify_BinderLoop.lean:242 *)
Theorem CL_whnf_sort:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (u:CL_Level).
    CL_whnf mode eager env (FF + 2) d (CL_Expr_sort u) = CL_Except_ok (CL_Expr_sort u)
Proof
  rpt gen_tac >>
  `FF + 2 = SUC (SUC FF)` by simp [ADD1] >>
  `?n. CL_whnfLoopFuel = SUC n` by
    (qexists_tac `4611686018427387903` >> simp [ADD1, CL_whnfLoopFuel_def]) >>
  pop_assum strip_assume_tac >>
  asm_simp_tac (srw_ss())
    [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_pureFns_def, Once CL_coreKnot_CheckM_def,
     CL_whnfBody_CheckM_def, Once CL_whnfLoop_CheckM_def,
     CL_whnfStep_CheckM_def] >>
  simp [Once CL_coreKnot_CheckM_def, CL_whnfCoreBody_CheckM_def,
        CL_Except_bind_simps, CL_reduceNat_CheckM_def,
        CL_unfoldDefinition_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.inferLamsOut_atF  Verify_BinderLoop.lean:261 *)
Theorem CL_inferLamsOut_atF:
  !(d:num) (stk:CL_Expr list) (j:num) (cur:CL_Expr) (FF:num).
    CL_inferLamsOut_FueledM d stk j cur FF = CL_inferLamsOut_CheckM d stk j cur
Proof
  gen_tac >> Induct_on `stk` >>
  asm_simp_tac (srw_ss())
    [CL_inferLamsOut_FueledM_def, CL_inferLamsOut_CheckM_def, CL_FueledM_pure_def]
QED

(* Lean: ConLeche.inferLamsLeaf_atF  Verify_BinderLoop.lean:268 *)
Theorem CL_inferLamsLeaf_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (FF:num).
    CL_inferLamsLeaf_FueledM (CL_fueledFns mode eager env) d t k fvs stk FF =
      CL_inferLamsLeaf_CheckM (CL_pureFns mode eager env FF) d t k fvs stk
Proof
  simp [CL_inferLamsLeaf_FueledM_def, CL_inferLamsLeaf_CheckM_def,
        CL_FueledM_bind_def, CL_fueledFns_def, CL_inferTypeCore_def, CL_inferLamsOut_atF]
QED
