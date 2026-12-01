Theory CL3_Verify_InferLemmas_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_PropRead CL3_Kernel_TypeChecker_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality iota_exists_bool:
  (?b:bool. P b) <=> P T \/ P F
Proof
  eq_tac
  >- (strip_tac >> Cases_on ‘b’ >> fs []) >>
  strip_tac >- (qexists_tac ‘T’ >> simp []) >>
  qexists_tac ‘F’ >> simp []
QED

Triviality iota_success_simps:
  ((if p then m else CL_Except_ok NONE) = CL_Except_ok (SOME w) <=>
   p /\ m = CL_Except_ok (SOME w)) /\
  ((if p then n else CL_Except_ok T) = CL_Except_ok T <=>
   (p ==> n = CL_Except_ok T)) /\
  (CL_Except_bind mb (\b. if b then CL_Except_ok (SOME v) else CL_Except_ok NONE) =
     CL_Except_ok (SOME w) <=> mb = CL_Except_ok T /\ w = v) /\
  (CL_Except_bind mb (\b. if b then n else CL_Except_ok F) = CL_Except_ok T <=>
   mb = CL_Except_ok T /\ n = CL_Except_ok T) /\
  (CL_Except_bind mb (\b. if b then n else CL_Except_ok T) = CL_Except_ok T <=>
   ?b. mb = CL_Except_ok b /\ (b ==> n = CL_Except_ok T)) /\
  (CL_liftFueled_CheckM msg ob = CL_Except_ok T <=> ob = SOME T)
Proof
  Cases_on ‘p’ >> Cases_on ‘ob’ >>
  simp [CL_Except_bind_ok, iota_exists_bool, CL_liftFueled_CheckM_def] >>
  metis_tac []
QED

(* Lean: ConLeche.iotaRec_inv  Verify_InferLemmas.lean:689 *)
Theorem CL_iotaRec_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (eout:CL_Expr).
    CL_iotaRecFueled mode eager env fuel d e = CL_Except_ok (SOME eout) ==>
    (?(c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (induct:CL_Name) (r:CL_RecRule).
       CL_Expr_getAppFn e = CL_Expr_const c us /\
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
       LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
       LENGTH us = LENGTH cv.levelParams /\
       CL_prepareMajorFueled mode eager env fuel d c isK rules
         (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)) =
         CL_Except_ok major /\
       CL_Expr_getAppFn major = CL_Expr_const cj usj /\
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF induct) /\
       FIND (\(r':CL_RecRule). r'.ctor = cj) rules = SOME r /\
       LENGTH (CL_Expr_getAppArgs major) = cnP + r.nfields /\
       (CL_CheckMode_verifiedChecks mode ==>
        (?(c3:bool).
           CL_iotaCaseAt_CheckM (CL_pureFns mode eager env fuel).whnf (CL_Env_findQ env) isK induct
             (FST (CL_recFireComparands r cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP)) =
             CL_Except_ok c3 /\
           (c3 ==>
            CL_Level_isEquivList usj
              (FST (CL_recFireComparands r cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP)) =
              SOME T /\
            CL_defEqListFueled mode eager env fuel d (TAKE cnP (CL_Expr_getAppArgs major))
              (SND (CL_recFireComparands r cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP)) =
              CL_Except_ok T /\
            CL_iotaCertsFullFueled mode eager env fuel d
              (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
              (CL_Expr_getAppArgs major) =
              CL_Except_ok T /\
            CL_iotaIndexOkFueled mode eager env fuel d mI rP cnP
              (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
              (CL_Expr_getAppArgs major)
              (DROP rP (TAKE mI (CL_Expr_getAppArgs e))) =
              CL_Except_ok T))) /\
       eout =
         CL_RecRule_iotaReduct r cv.levelParams us rP
           (TAKE rP (CL_Expr_getAppArgs e) ++ DROP cnP (CL_Expr_getAppArgs major)))
Proof
  rpt gen_tac >>
  simp [CL_iotaRecFueled_def, CL_iotaRec_CheckM_def,
        GSYM CL_prepareMajorFueled_def, GSYM CL_defEqListFueled_def,
        GSYM CL_iotaCertsFullFueled_def, GSYM CL_iotaIndexOkFueled_def] >>
  Cases_on ‘CL_Expr_getAppFn e’ >> simp [] >>
  rename1 ‘CL_Env_findQ env c’ >>
  Cases_on ‘CL_Env_findQ env c’ >> simp [] >>
  Cases_on ‘x’ >> simp [] >>
  IF_CASES_TAC >> simp [] >>
  simp [Once CL_Except_bind_ok] >> strip_tac >>
  qmatch_asmsub_rename_tac ‘CL_prepareMajorFueled _ _ _ _ _ _ _ _ _ = CL_Except_ok major’ >>
  Cases_on ‘CL_Expr_getAppFn major’ >> fs [] >>
  qmatch_asmsub_rename_tac ‘CL_Expr_getAppFn major = CL_Expr_const cj usj’ >>
  Cases_on ‘CL_Env_findQ env cj’ >> fs [] >>
  qmatch_asmsub_rename_tac ‘CL_Env_findQ env cj = SOME ci’ >>
  Cases_on ‘ci’ >> fs [] >>
  qmatch_asmsub_rename_tac ‘FIND (\(r':CL_RecRule). r'.ctor = cj) rules’ >>
  Cases_on ‘FIND (\(r':CL_RecRule). r'.ctor = cj) rules’ >> fs [] >>
  qmatch_asmsub_rename_tac ‘CL_Expr_getAppFn e = CL_Expr_const c us’ >>
  qmatch_asmsub_rename_tac ‘CL_Env_findQ env c =
    SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)’ >>
  qmatch_asmsub_rename_tac ‘CL_Env_findQ env cj =
    SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF induct)’ >>
  qmatch_asmsub_rename_tac ‘FIND (\(r':CL_RecRule). r'.ctor = cj) rules = SOME r’ >>
  fs [iota_success_simps] >>
  map_every qexists_tac [‘c’, ‘us’, ‘cv’, ‘mI’, ‘rP’, ‘isK’, ‘rules’,
                        ‘major’, ‘cj’, ‘usj’, ‘cvj’, ‘cnP’, ‘cnF’, ‘induct’, ‘r’] >>
  fs []
QED
