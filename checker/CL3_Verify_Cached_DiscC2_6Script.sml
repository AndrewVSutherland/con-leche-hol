Theory CL3_Verify_Cached_DiscC2_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Core
  CLT_Kernel_CoreDefs CLT_Kernel_Level CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.setaBodyP  Verify_Cached_DiscC2.lean:202 *)
Definition CL_Cached_setaBodyP_CheckM_def:
  (CL_Cached_setaBodyP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (wtb:CL_Expr)
    (c:CL_Name)
    (us:CL_Level list)
    (cvc:CL_ConstantVal)
    (TT:CL_Name)
    (us':CL_Level list)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable) =
    if caps.eta /\
       tbl.ctor = c /\
       LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
       LENGTH us' = LENGTH cvT.levelParams /\
       cvc.levelParams = cvT.levelParams then
      CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquivList us us')) (\(r1:bool).
      if r1 then
        CL_Except_bind (CL_defEqList_CheckM r env depth (TAKE tbl.numParams (CL_Expr_getAppArgs a))
             (CL_Expr_getAppArgs wtb)) (\(r2:bool).
        if r2 then
          CL_defEqList_CheckM r env depth (DROP tbl.numParams (CL_Expr_getAppArgs a))
            (CL_etaProjs TT b tbl.numFields)
        else
          CL_Except_ok F)
      else
        CL_Except_ok F)
    else
      CL_Except_ok F
End

Definition CL_Cached_setaBodyP_CheckCM_def:
  (CL_Cached_setaBodyP_CheckCM : CL_CoreFns_CheckCM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (wtb:CL_Expr)
    (c:CL_Name)
    (us:CL_Level list)
    (cvc:CL_ConstantVal)
    (TT:CL_Name)
    (us':CL_Level list)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable) =
    if caps.eta /\
       tbl.ctor = c /\
       LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
       LENGTH us' = LENGTH cvT.levelParams /\
       cvc.levelParams = cvT.levelParams then
      CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquivList us us')) (\(r1:bool).
      if r1 then
        CL_StateT_bind (CL_defEqList_CheckCM r env depth (TAKE tbl.numParams (CL_Expr_getAppArgs a))
             (CL_Expr_getAppArgs wtb)) (\(r2:bool).
        if r2 then
          CL_defEqList_CheckCM r env depth (DROP tbl.numParams (CL_Expr_getAppArgs a))
            (CL_etaProjs TT b tbl.numFields)
        else
          CL_StateT_pure F)
      else
        CL_StateT_pure F)
    else
      CL_StateT_pure F
End

Definition CL_Cached_setaBodyP_FueledM_def:
  (CL_Cached_setaBodyP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (wtb:CL_Expr)
    (c:CL_Name)
    (us:CL_Level list)
    (cvc:CL_ConstantVal)
    (TT:CL_Name)
    (us':CL_Level list)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable) =
    if caps.eta /\
       tbl.ctor = c /\
       LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
       LENGTH us' = LENGTH cvT.levelParams /\
       cvc.levelParams = cvT.levelParams then
      CL_FueledM_bind (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquivList us us'))
        (\(r1:bool).
           if r1 then
             CL_FueledM_bind
               (CL_defEqList_FueledM r env depth (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                  (CL_Expr_getAppArgs wtb))
               (\(r2:bool).
                  if r2 then
                    CL_defEqList_FueledM r env depth (DROP tbl.numParams (CL_Expr_getAppArgs a))
                      (CL_etaProjs TT b tbl.numFields)
                  else
                    CL_FueledM_pure F)
           else
             CL_FueledM_pure F)
    else
      CL_FueledM_pure F
End

(* Lean: ConLeche.Cached.seta_body  Verify_Cached_DiscC2.lean:221 *)
Theorem CL_Cached_seta_body_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_Env_findTableQ env TT = SOME tbl ==>
    CL_structEtaCertWith_CheckM r env d a b wtb =
      CL_Cached_setaBodyP_CheckM r env d a b wtb c us cvc TT us' cvT caps tbl
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def, CL_Cached_setaBodyP_CheckM_def]
QED

Theorem CL_Cached_seta_body_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_Env_findTableQ env TT = SOME tbl ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb =
      CL_Cached_setaBodyP_CheckCM r env d a b wtb c us cvc TT us' cvT caps tbl
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def, CL_Cached_setaBodyP_CheckCM_def]
QED

(* Lean: ConLeche.Cached.seta_notConst  Verify_Cached_DiscC2.lean:238 *)
Theorem CL_Cached_seta_notConst_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
    (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn a = CL_Expr_const c us ==> F) ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def] >>
  Cases_on `CL_Expr_getAppFn a` >>
  fs [] >>
  metis_tac []
QED

Theorem CL_Cached_seta_notConst_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
    (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn a = CL_Expr_const c us ==> F) ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def] >>
  Cases_on `CL_Expr_getAppFn a` >>
  fs [] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.seta_notCtor  Verify_Cached_DiscC2.lean:245 *)
Theorem CL_Cached_seta_notCtor_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    (!(cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==> F) ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def] >>
  Cases_on `CL_Env_findQ env c` >>
  fs [] >>
  Cases_on `x` >>
  fs [] >>
  metis_tac []
QED

Theorem CL_Cached_seta_notCtor_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    (!(cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==> F) ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def] >>
  Cases_on `CL_Env_findQ env c` >>
  fs [] >>
  Cases_on `x` >>
  fs [] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.seta_arity  Verify_Cached_DiscC2.lean:253 *)
Theorem CL_Cached_seta_arity_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    ~(LENGTH (CL_Expr_getAppArgs a) = cnP + cnF) ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def]
QED

Theorem CL_Cached_seta_arity_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    ~(LENGTH (CL_Expr_getAppArgs a) = cnP + cnF) ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def]
QED

(* Lean: ConLeche.Cached.seta_notConstT  Verify_Cached_DiscC2.lean:263 *)
Theorem CL_Cached_seta_notConstT_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    (!(TT:CL_Name) (us':CL_Level list). CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==> F) ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def] >>
  Cases_on `CL_Expr_getAppFn wtb` >>
  fs [] >>
  metis_tac []
QED

Theorem CL_Cached_seta_notConstT_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    (!(TT:CL_Name) (us':CL_Level list). CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==> F) ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def] >>
  Cases_on `CL_Expr_getAppFn wtb` >>
  fs [] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.seta_notInd  Verify_Cached_DiscC2.lean:275 *)
Theorem CL_Cached_seta_notInd_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def] >>
  Cases_on `CL_Env_findQ env TT` >>
  fs [] >>
  Cases_on `x` >>
  fs [] >>
  metis_tac []
QED

Theorem CL_Cached_seta_notInd_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def] >>
  Cases_on `CL_Env_findQ env TT` >>
  fs [] >>
  Cases_on `x` >>
  fs [] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.seta_noTable  Verify_Cached_DiscC2.lean:290 *)
Theorem CL_Cached_seta_noTable_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_Env_findTableQ env TT = NONE ==>
    CL_structEtaCertWith_CheckM r env d a b wtb = CL_Except_ok F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckM_def]
QED

Theorem CL_Cached_seta_noTable_CheckCM:
  !(r:CL_CoreFns_CheckCM) (d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
    CL_Expr_getAppFn a = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
    LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
    CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_Env_findTableQ env TT = NONE ==>
    CL_structEtaCertWith_CheckCM r env d a b wtb = CL_StateT_pure F
Proof
  rpt strip_tac >>
  fs [CL_structEtaCertWith_CheckCM_def]
QED
