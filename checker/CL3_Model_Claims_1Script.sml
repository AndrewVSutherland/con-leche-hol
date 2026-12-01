Theory CL3_Model_Claims_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eq_of_IsTy_of_ne_pt  Model_Claims.lean:40 *)
Theorem CL_Model_eq_of_IsTy_of_ne_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(x:'V) (y:'V).
       CL_SetTheory_IsTy L x ==>
       CL_SetTheory_IsTy L y ==>
       (x <> CL_SetTheory_pt L ==> y <> CL_SetTheory_pt L ==> x = y) ==>
       x = y)
Proof
  metis_tac [CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.Model.WhnfCoreClaim  Model_Claims.lean:49 *)
Definition CL_Model_WhnfCoreClaim_def:
  (CL_Model_WhnfCoreClaim : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (e':CL_Expr) (Deltaa:CL_Term_Term list).
      CL_whnfCore CL_CheckMode_verified F env fuel d e F = CL_Except_ok e' ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      (!(ea:CL_Term_Term) (ea':CL_Term_Term).
         CL_Model_CtxOk L env m phi d Deltaa e ==>
         CL_Verify_denote m env phi d e = SOME ea ==>
         CL_Verify_denote m env phi d e' = SOME ea' ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ea) ==>
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
            CL_Semantics_WellDenoted L rho ea') /\
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
            CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea'))
End

(* Lean: ConLeche.Model.WhnfClaim  Model_Claims.lean:68 *)
Definition CL_Model_WhnfClaim_def:
  (CL_Model_WhnfClaim : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (e':CL_Expr) (Deltaa:CL_Term_Term list).
      CL_whnf CL_CheckMode_verified F env fuel d e = CL_Except_ok e' ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      (!(ea:CL_Term_Term) (ea':CL_Term_Term).
         CL_Model_CtxOk L env m phi d Deltaa e ==>
         CL_Verify_denote m env phi d e = SOME ea ==>
         CL_Verify_denote m env phi d e' = SOME ea' ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ea) ==>
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
            CL_Semantics_WellDenoted L rho ea') /\
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
            CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea'))
End

(* Lean: ConLeche.Model.DefEqClaim  Model_Claims.lean:86 *)
Definition CL_Model_DefEqClaim_def:
  (CL_Model_DefEqClaim : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (a:CL_Expr) (b:CL_Expr) (Deltaa:CL_Term_Term list).
      CL_isDefEqCore CL_CheckMode_verified F env fuel d a b = CL_Except_ok T ==>
      CL_Expr_WScoped d a ==>
      CL_Expr_looseBVarsBounded 0 a ==>
      CL_Expr_LeavesBounded a ==>
      CL_Expr_WScoped d b ==>
      CL_Expr_looseBVarsBounded 0 b ==>
      CL_Expr_LeavesBounded b ==>
      (!(aa:CL_Term_Term) (ba:CL_Term_Term).
         CL_Model_CtxOk L env m phi d Deltaa a ==>
         CL_Model_CtxOk L env m phi d Deltaa b ==>
         CL_Verify_denote m env phi d a = SOME aa ==>
         CL_Verify_denote m env phi d b = SOME ba ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho aa) ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ba) ==>
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            CL_Semantics_interp L rho aa <> CL_SetTheory_pt L ==>
            CL_Semantics_interp L rho ba <> CL_SetTheory_pt L ==>
            CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))
End

(* Lean: ConLeche.Model.InferClaim  Model_Claims.lean:109 *)
Definition CL_Model_InferClaim_def:
  (CL_Model_InferClaim : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr) (Deltaa:CL_Term_Term list).
      CL_inferTypeCore CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      (!(ea:CL_Term_Term) (ta:CL_Term_Term).
         CL_Model_CtxOk L env m phi d Deltaa e ==>
         CL_Verify_denote m env phi d e = SOME ea ==>
         CL_Verify_denote m env phi d t = SOME ta ==>
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho ea) /\
         (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta) /\
         (!(rho:num -> 'V).
            CL_Semantics_Sat L Deltaa rho ==>
            L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)))
End
