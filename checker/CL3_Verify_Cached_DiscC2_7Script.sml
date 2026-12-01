Theory CL3_Verify_Cached_DiscC2_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_StateC CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs
  CLT_Verify_Shift CLT_Kernel_Level CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
  CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_3
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_7 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_EnvBound_1 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_DiscC2_1 CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4
  CL3_Verify_Cached_DiscC2_5 CL3_Verify_Cached_DiscC2_6 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.setaBodyP *)
Definition CL_Cached_setaBodyP_PairM_def:
  (CL_Cached_setaBodyP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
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
      CL_PairM_bind (CL_liftFueled_PairM (CL_Str "level comparison") (CL_Level_isEquivList us us'))
        (\(r1:bool).
           if r1 then
             CL_PairM_bind
               (CL_defEqList_PairM r env depth (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                  (CL_Expr_getAppArgs wtb))
               (\(r2:bool).
                  if r2 then
                    CL_defEqList_PairM r env depth (DROP tbl.numParams (CL_Expr_getAppArgs a))
                      (CL_etaProjs TT b tbl.numFields)
                  else
                    CL_PairM_pure F)
           else
             CL_PairM_pure F)
    else
      CL_PairM_pure F
End

(* Aux: added instances of ConLeche.Cached.seta_body *)
Theorem CL_Cached_seta_body_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_Env_findTableQ env TT = SOME tbl ==>
       CL_structEtaCertWith_FueledM r env d a b wtb =
         CL_Cached_setaBodyP_FueledM r env d a b wtb c us cvc TT us' cvT caps tbl)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def, CL_Cached_setaBodyP_FueledM_def]
QED

Theorem CL_Cached_seta_body_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_Env_findTableQ env TT = SOME tbl ==>
       CL_structEtaCertWith_PairM r env d a b wtb =
         CL_Cached_setaBodyP_PairM r env d a b wtb c us cvc TT us' cvT caps tbl)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def, CL_Cached_setaBodyP_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.seta_notConst *)
Theorem CL_Cached_seta_notConst_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
       (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn a = CL_Expr_const c us ==> F) ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def] >>
  Cases_on `CL_Expr_getAppFn a` >> fs []
QED

Theorem CL_Cached_seta_notConst_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
       (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn a = CL_Expr_const c us ==> F) ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def] >>
  Cases_on `CL_Expr_getAppFn a` >> fs []
QED

(* Aux: added instances of ConLeche.Cached.seta_notCtor *)
Theorem CL_Cached_seta_notCtor_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       (!(cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
          CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==> F) ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def] >>
  Cases_on `CL_Env_findQ env c` >> fs [] >> Cases_on `x` >> fs []
QED

Theorem CL_Cached_seta_notCtor_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       (!(cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
          CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==> F) ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def] >>
  Cases_on `CL_Env_findQ env c` >> fs [] >> Cases_on `x` >> fs []
QED

(* Aux: added instances of ConLeche.Cached.seta_arity *)
Theorem CL_Cached_seta_arity_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       ~(LENGTH (CL_Expr_getAppArgs a) = cnP + cnF) ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def]
QED

Theorem CL_Cached_seta_arity_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       ~(LENGTH (CL_Expr_getAppArgs a) = cnP + cnF) ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.seta_notConstT *)
Theorem CL_Cached_seta_notConstT_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       (!(TT:CL_Name) (us':CL_Level list). CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==> F) ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def] >>
  Cases_on `CL_Expr_getAppFn wtb` >> fs []
QED

Theorem CL_Cached_seta_notConstT_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       (!(TT:CL_Name) (us':CL_Level list). CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==> F) ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def] >>
  Cases_on `CL_Expr_getAppFn wtb` >> fs []
QED

(* Aux: added instances of ConLeche.Cached.seta_notInd *)
Theorem CL_Cached_seta_notInd_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def] >>
  Cases_on `CL_Env_findQ env TT` >> fs [] >> Cases_on `x` >> fs []
QED

Theorem CL_Cached_seta_notInd_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def] >>
  Cases_on `CL_Env_findQ env TT` >> fs [] >> Cases_on `x` >> fs []
QED

(* Aux: added instances of ConLeche.Cached.seta_noTable *)
Theorem CL_Cached_seta_noTable_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_Env_findTableQ env TT = NONE ==>
       CL_structEtaCertWith_FueledM r env d a b wtb = CL_FueledM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_FueledM_def]
QED

Theorem CL_Cached_seta_noTable_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (env:CL_Env) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Expr_getAppFn a = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) ==>
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF ==>
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_Env_findTableQ env TT = NONE ==>
       CL_structEtaCertWith_PairM r env d a b wtb = CL_PairM_pure F)
Proof
  rpt strip_tac >> fs [CL_structEtaCertWith_PairM_def]
QED

Theorem seta_defEqList_ok[local]:
  !xs ys. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d xs ys)
Proof
  Induct >> Cases_on `ys` >> simp [CL_defEqList_FueledM_def, CL_FueledM_ok_pure] >>
  gen_tac >> MATCH_MP_TAC CL_FueledM_ok_bind >>
  conj_tac
  >- (rw [CL_fueledFns_def, CL_FueledM_ok_def] >> drule_then MATCH_MP_TAC CL_isDefEqCore_mono >> first_assum ACCEPT_TAC) >>
  Cases >> fs [CL_FueledM_ok_pure]
QED

Theorem seta_list_bind_ok[local]:
  CL_FueledM_ok
    (CL_FueledM_bind (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d xs ys)
       (\r. if r then CL_defEqList_FueledM (CL_fueledFns mode eager env) env d zs ws
            else CL_FueledM_pure F))
Proof
  MATCH_MP_TAC CL_FueledM_ok_bind >> simp [seta_defEqList_ok] >>
  Cases >> simp [seta_defEqList_ok, CL_FueledM_ok_pure]
QED

Theorem seta_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem seta_runs_bind[local]:
  (?a. CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\ CL_Cached_Runs m a /\ CL_Cached_Runs (k a) b) ==>
  CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  rw [CL_FueledM_ok_def, CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  qexists_tac `FF + FF'` >> qexists_tac `a` >>
  `FF <= FF + FF' /\ FF' <= FF + FF'` by decide_tac >>
  metis_tac []
QED

val seta_lev_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_isEquivListLM_spec;
val seta_lift_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_liftFueled_spec;
val seta_list_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_defEqListC_spec;
val seta_projs_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_projNodesC_spec;

(* Lean: ConLeche.Cached.structEtaCertWithC_spec  Verify_Cached_DiscC2.lean:309 *)
Theorem CL_Cached_structEtaCertWithC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d wtb ==>
       CL_Triple_CheckCM (CL_Cached_structEtaCertWithI mode (CL_mkFEnv env) eager f d a b wtb)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_structEtaCertWith_FueledM (CL_fueledFns mode eager env) env d a b wtb) v))
Proof
  simp [CL_Triple_CheckCM_run, Once CL_Cached_structEtaCertWithI_def,
        CL_structEtaCertWith_FueledM_def, CL_StateT_bind_pure,
        CL_Cached_mkFEnv_find_fun, CL_Cached_mkFEnv_findTable_fun, CL_Expr_getAppArgsC_spec] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> ntac 4 disch_tac >> rpt gen_tac >> disch_tac >>
  Cases_on `CL_Expr_getAppFn a` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rename1 `CL_Expr_getAppFn a = CL_Expr_const c us` >>
  Cases_on `CL_Env_findQ env c` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `x` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rename1 `CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT)` >>
  Cases_on `LENGTH (CL_Expr_getAppArgs a) = cnP + cnF` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `CL_Expr_getAppFn wtb` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rename1 `CL_Expr_getAppFn wtb = CL_Expr_const TT us'` >>
  Cases_on `CL_Env_findQ env TT` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `x` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rename1 `CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps)` >>
  Cases_on `CL_Env_findTableQ env TT` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rename1 `CL_Env_findTableQ env TT = SOME tbl` >>
  qmatch_goalsub_abbrev_tac `CL_Cached_Runs (if guard then _ else _) _` >> Cases_on `guard` >>
  fs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  fs [CL_StateT_bind_ok] >> rpt (qpat_x_assum `?a s. _` strip_assume_tac) >>
  drule_all seta_lev_run >> strip_tac >> gvs [] >>
  drule_all seta_lift_run >> strip_tac >>
  rename1 `CL_Cached_Runs (CL_liftFueled_FueledM _ _) r1` >>
  `CL_Cached_AllWS d (TAKE (tbl:CL_ProjTable).numParams (CL_Expr_getAppArgs a)) /\
   CL_Cached_AllWS d (DROP (tbl:CL_ProjTable).numParams (CL_Expr_getAppArgs a)) /\
   CL_Cached_AllWS d (CL_Expr_getAppArgs wtb) /\
   CL_Cached_AllWS d (CL_Cached_projsOf TT b (COUNT_LIST (tbl:CL_ProjTable).numFields))` by
    metis_tac [CL_Cached_allWS_getAppArgs, CL_Cached_AllWS_take, CL_Cached_AllWS_drop,
               CL_Cached_allWS_projsOf] >>
  Cases_on `r1` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure]
  >- (fs [CL_StateT_bind_ok] >> rpt (qpat_x_assum `?a s. _` strip_assume_tac) >>
      drule_all seta_list_run >> strip_tac >>
      rename1 `CL_Cached_Runs (CL_defEqList_FueledM _ _ _ (TAKE _ _) _) r2` >>
      qpat_x_assum `CL_Cached_defEqListI _ _ _ _ _ (TAKE _ _) _ _ = _` kall_tac >>
      Cases_on `r2` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure]
      >- (fs [CL_StateT_bind_ok] >> rpt (qpat_x_assum `?a s. _` strip_assume_tac) >>
          drule_all seta_projs_run >> strip_tac >> gvs [] >>
          drule_all seta_list_run >> strip_tac >>
          conj_tac >- first_assum ACCEPT_TAC >>
          MATCH_MP_TAC seta_runs_bind >> qexists_tac `T` >> fs [seta_lift_ok, seta_list_bind_ok, CL_Cached_etaProjs_eq] >>
          MATCH_MP_TAC seta_runs_bind >> qexists_tac `T` >> fs [seta_defEqList_ok]) >>
      gvs [] >> TRY (conj_tac >- first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC seta_runs_bind >> qexists_tac `T` >> fs [seta_lift_ok, seta_list_bind_ok] >>
      MATCH_MP_TAC seta_runs_bind >> qexists_tac `F` >> fs [seta_defEqList_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]) >>
  gvs [] >> TRY (conj_tac >- first_assum ACCEPT_TAC) >>
  MATCH_MP_TAC seta_runs_bind >> qexists_tac `F` >> fs [seta_lift_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED
