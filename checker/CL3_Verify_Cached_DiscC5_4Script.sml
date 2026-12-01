Theory CL3_Verify_Cached_DiscC5_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC CLT3_Cached_CoreC CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_FEnv
  CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2
  CL3_Verify_Cached_DiscC5_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.bindersLeafI  Verify_Cached_DiscC5.lean:184 *)
Definition CL_Cached_bindersLeafI_def:
  (CL_Cached_bindersLeafI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (lam:bool)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_StateT_bind (CL_Cached_instListRevM b1 fvs 0) (\(o1:CL_Expr).
    CL_StateT_bind (CL_Cached_instListRevM b2 fvs 0) (\(o2:CL_Expr).
    CL_Cached_defeqBindersInnerI mode fe eager lv lam d o1 o2))
End

(* Lean: ConLeche.Cached.bindersStepI  Verify_Cached_DiscC5.lean:192 *)
Definition CL_Cached_bindersStepI_def:
  (CL_Cached_bindersStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (lam:bool)
    (n:num)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    case CL_Expr_binderPairQ lam b1 b2 of
      SOME (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) =>
          CL_Cached_defeqBindersI mode fe eager lv lam n (d + 1) fvs (FST q) (FST (SND q))
            (FST (SND (SND q)))
            (SND (SND (SND q)))
    | NONE => CL_Cached_bindersLeafI mode fe eager lv lam d fvs b1 b2
End

(* Lean: ConLeche.Cached.defeqBindersI_zero  Verify_Cached_DiscC5.lean:199 *)
Theorem CL_Cached_defeqBindersI_zero:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_Cached_defeqBindersI mode fe eager lv lam 0 d fvs ty1 body1 ty2 body2 =
         CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\(dom2:CL_Expr).
         CL_StateT_bind (CL_Cached_defeqDomainI mode fe eager lv d fvs ty1 ty2 dom2) (\(r:bool).
         if r then
           CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar d dom2) fvs)) (\(fvs':CL_Expr list).
           CL_Cached_bindersLeafI mode fe eager lv lam d fvs' body1 body2)
         else
           CL_StateT_pure F)))
Proof
  rw [] >>
  simp [Once CL_Cached_defeqBindersI_def, CL_Cached_bindersLeafI_def]
QED

(* Lean: ConLeche.Cached.defeqBindersI_succ  Verify_Cached_DiscC5.lean:208 *)
Theorem CL_Cached_defeqBindersI_succ:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (lam:bool) (n:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       CL_Cached_defeqBindersI mode fe eager lv lam (n + 1) d fvs ty1 body1 ty2 body2 =
         CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\(dom2:CL_Expr).
         CL_StateT_bind (CL_Cached_defeqDomainI mode fe eager lv d fvs ty1 ty2 dom2) (\(r:bool).
         if r then
           CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar d dom2) fvs)) (\(fvs':CL_Expr list).
           CL_Cached_bindersStepI mode fe eager lv lam n d fvs' body1 body2)
         else
           CL_StateT_pure F)))
Proof
  rw [] >>
  simp [GSYM ADD1, Once CL_Cached_defeqBindersI_def, CL_Cached_bindersStepI_def] >>
  Cases_on `CL_Expr_binderPairQ lam body1 body2` >> gvs [CL_Cached_bindersLeafI_def] >>
  PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.Cached.bindersLeafP  Verify_Cached_DiscC5.lean:231 *)
Definition CL_Cached_bindersLeafP_CheckM_def:
  (CL_Cached_bindersLeafP_CheckM : CL_CoreFns_CheckM -> CL_CheckMode -> bool -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (mode:CL_CheckMode)
    (lam:bool)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_defeqBindersInner_CheckM mode r lam d (CL_Expr_instantiateList b1 fvs 0)
      (CL_Expr_instantiateList b2 fvs 0)
End

Definition CL_Cached_bindersLeafP_FueledM_def:
  (CL_Cached_bindersLeafP_FueledM : CL_CoreFns_FueledM -> CL_CheckMode -> bool -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (mode:CL_CheckMode)
    (lam:bool)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_defeqBindersInner_FueledM mode r lam d (CL_Expr_instantiateList b1 fvs 0)
      (CL_Expr_instantiateList b2 fvs 0)
End

(* Lean: ConLeche.Cached.bindersStepP  Verify_Cached_DiscC5.lean:236 *)
Definition CL_Cached_bindersStepP_CheckM_def:
  (CL_Cached_bindersStepP_CheckM : CL_CoreFns_CheckM -> CL_CheckMode -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (mode:CL_CheckMode)
    (lam:bool)
    (n:num)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    case CL_Expr_binderPairQ lam b1 b2 of
      SOME (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) =>
          CL_defeqBinders_CheckM mode r lam n (d + 1) fvs (FST q) (FST (SND q)) (FST (SND (SND q)))
            (SND (SND (SND q)))
    | NONE => CL_Cached_bindersLeafP_CheckM r mode lam d fvs b1 b2
End

Definition CL_Cached_bindersStepP_FueledM_def:
  (CL_Cached_bindersStepP_FueledM : CL_CoreFns_FueledM -> CL_CheckMode -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (mode:CL_CheckMode)
    (lam:bool)
    (n:num)
    (d:num)
    (fvs:CL_Expr list)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    case CL_Expr_binderPairQ lam b1 b2 of
      SOME (q:CL_Expr # (CL_Expr # (CL_Expr # CL_Expr))) =>
          CL_defeqBinders_FueledM mode r lam n (d + 1) fvs (FST q) (FST (SND q)) (FST (SND (SND q)))
            (SND (SND (SND q)))
    | NONE => CL_Cached_bindersLeafP_FueledM r mode lam d fvs b1 b2
End

(* Lean: ConLeche.Cached.defeqBinders_zero  Verify_Cached_DiscC5.lean:243 *)
Theorem CL_Cached_defeqBinders_zero_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (lam:bool) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
    CL_defeqBinders_CheckM mode r lam 0 d fvs ty1 body1 ty2 body2 =
      CL_Except_bind (CL_defeqDomain_CheckM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0)) (\(r1:bool).
      if r1 then
        CL_Cached_bindersLeafP_CheckM r mode lam d
          (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
          body1
          body2
      else
        CL_Except_ok F)
Proof
  rpt gen_tac >>
  simp [Once CL_defeqBinders_CheckM_def, CL_Cached_bindersLeafP_CheckM_def]
QED

(* Lean: ConLeche.Cached.defeqBinders_succ  Verify_Cached_DiscC5.lean:250 *)
Theorem CL_Cached_defeqBinders_succ_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (lam:bool) (n:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
    CL_defeqBinders_CheckM mode r lam (n + 1) d fvs ty1 body1 ty2 body2 =
      CL_Except_bind (CL_defeqDomain_CheckM r d fvs ty1 ty2 (CL_Expr_instantiateList ty2 fvs 0)) (\(r1:bool).
      if r1 then
        CL_Cached_bindersStepP_CheckM r mode lam n d
          (CL_Expr_fvar d (CL_Expr_instantiateList ty2 fvs 0) :: fvs)
          body1
          body2
      else
        CL_Except_ok F)
Proof
  rpt gen_tac >>
  simp [GSYM ADD1, Once CL_defeqBinders_CheckM_def, CL_Cached_bindersStepP_CheckM_def] >>
  Cases_on `CL_Expr_binderPairQ lam body1 body2` >> gvs [CL_Cached_bindersLeafP_CheckM_def] >>
  PairCases_on `x` >> simp []
QED
