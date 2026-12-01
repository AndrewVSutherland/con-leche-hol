Theory CL3_Verify_Inductives_ClassMatchRun_1
Ancestors
  CLT_Prelude CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Kernel_ExprOps_1 CL_Verify_Subst_1 CLT_Verify_Shift CLT3_Kernel_ExprOps CLT3_Kernel_Error
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Kernel_ExprOps CL_Kernel_Expr_2 CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT3_Kernel_Inductives_Positivity CL_Kernel_Expr_1
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_ExceptBind_1 CL3_Verify_Level_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.ErasedEq.ranges  Verify_Inductives_ClassMatchRun.lean:35 *)
Theorem CL_Expr_ErasedEq_ranges:
  !(a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==>
    CL_Expr_fvarRange a = CL_Expr_fvarRange b /\ CL_Expr_bvarBound a = CL_Expr_bvarBound b
Proof
  Induct >> rpt gen_tac >> Cases_on `b` >>
  simp [CL_Expr_ErasedEq_def, CL_Expr_fvarRange_def, CL_Expr_bvarBound_def] >>
  strip_tac >> res_tac >> simp []
QED

(* Lean: ConLeche.replaceFVars_eq_of_erasedEq  Verify_Inductives_ClassMatchRun.lean:80 *)
Theorem CL_replaceFVars_eq_of_erasedEq:
  !(g:num -> CL_Expr option) (d:num).
    (!(i:num). i < d ==> IS_SOME (g i)) ==>
    (!(a:CL_Expr) (b:CL_Expr).
       CL_Expr_ErasedEq a b ==>
       CL_Expr_fvarsBelow d a ==>
       CL_Expr_replaceFVars g a = CL_Expr_replaceFVars g b)
Proof
  rpt gen_tac >> strip_tac >> Induct >> rpt gen_tac >> Cases_on `b` >>
  simp [CL_Expr_ErasedEq_def, CL_Expr_fvarsBelow_def, CL_Expr_replaceFVars_def] >>
  rpt strip_tac >> gvs [] >> res_tac >> simp [] >>
  rename1 `CL_Option_getD (g i) _ = _` >>
  Cases_on `g i` >> fs [CL_Option_getD_def] >> res_tac
QED

(* Lean: ConLeche.targetCanonParams_eq_of_erasedEq  Verify_Inductives_ClassMatchRun.lean:129 *)
Theorem CL_targetCanonParams_eq_of_erasedEq:
  !(pfvs:CL_Expr list) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==>
    CL_Expr_fvarB a <= LENGTH pfvs ==>
    CL_targetCanonParams pfvs a = CL_targetCanonParams pfvs b
Proof
  rpt strip_tac >> simp [CL_targetCanonParams_def] >>
  `!i. i < LENGTH pfvs ==> IS_SOME (oEL i pfvs)` by simp [oEL_THM] >>
  mp_tac (Q.SPECL [`\i. oEL i pfvs`, `LENGTH (pfvs:CL_Expr list)`] CL_replaceFVars_eq_of_erasedEq) >>
  simp [CL_Expr_fvarsBelow_iff] >> gs [CL_Expr_fvarB_eq] >> metis_tac []
QED

(* Lean: ConLeche.ParamMatch  Verify_Inductives_ClassMatchRun.lean:139 *)
Definition CL_ParamMatch_def:
  (CL_ParamMatch : CL_CheckerOps_CheckM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr -> CL_Expr -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    (a:CL_Expr)
    (b:CL_Expr) <=>
    CL_Expr_bvarB a = 0 /\
    CL_Expr_bvarB b = 0 /\
    CL_Expr_fvarB a <= LENGTH pfvs /\
    CL_Expr_fvarB b <= LENGTH pfvs /\
    (absM (CL_targetCanonParams pfvs a) = absM (CL_targetCanonParams pfvs b) \/
     (?(ta:CL_Expr). ops.inferType env d (absM (CL_targetCanonParams pfvs a)) = CL_Except_ok ta) /\
     (?(tb:CL_Expr). ops.inferType env d (absM (CL_targetCanonParams pfvs b)) = CL_Except_ok tb) /\
     ops.isDefEq env d (absM (CL_targetCanonParams pfvs a)) (absM (CL_targetCanonParams pfvs b)) =
       CL_Except_ok T)
End

Theorem classMatchRun_params_cons:
  CL_targetParamsDefEq_CheckM ops env d absM pfvs (a::ass) (b::bs) = CL_Except_ok T ==>
  CL_ParamMatch ops env d absM pfvs a b /\
  CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs = CL_Except_ok T
Proof
  simp [Once CL_targetParamsDefEq_CheckM_def] >>
  IF_CASES_TAC >> fs [] >> IF_CASES_TAC >>
  fs [CL_ParamMatch_def] >>
  simp [CL_Except_bind_ok] >> rpt strip_tac >>
  gvs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.targetParamsDefEq_true  Verify_Inductives_ClassMatchRun.lean:149 *)
Theorem CL_targetParamsDefEq_true:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (d:num) (absM:CL_Expr -> CL_Expr) (pfvs:CL_Expr list) (ass:CL_Expr list) (bs:CL_Expr list).
    CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs = CL_Except_ok T ==>
    LENGTH ass = LENGTH bs /\
    (!(i:num) (a:CL_Expr) (b:CL_Expr).
       oEL i ass = SOME a ==> oEL i bs = SOME b ==> CL_ParamMatch ops env d absM pfvs a b)
Proof
  rpt gen_tac >> qid_spec_tac `bs` >>
  (Induct_on `ass` >- (Cases >> simp [CL_targetParamsDefEq_CheckM_def, oEL_def])) >>
  (Cases_on `bs` >- simp [CL_targetParamsDefEq_CheckM_def]) >>
  rpt gen_tac >> strip_tac >> drule_then strip_assume_tac classMatchRun_params_cons >>
  res_tac >> simp [] >> Cases >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.targetClassMatch_true  Verify_Inductives_ClassMatchRun.lean:194 *)
Theorem CL_targetClassMatch_true:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (lvls:CL_Level list) (ds:CL_Expr list) (eds:CL_Expr list).
    CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds lvls eds = CL_Except_ok T ==>
    CL_Level_isEquivList us lvls = SOME T /\
    CL_targetParamsDefEq_CheckM ops env (LENGTH pfvs + LENGTH formerTys)
      (CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
         (CL_targetHoles formerTys (LENGTH pfvs)))
      pfvs
      ds
      eds =
      CL_Except_ok T
Proof
  rw [CL_targetClassMatch_CheckM_def] >> fs []
QED

(* Lean: ConLeche.ErasedEqs  Verify_Inductives_ClassMatchRun.lean:211 *)
Definition CL_ErasedEqs_def:
  ((CL_ErasedEqs : CL_Expr list -> CL_Expr list -> bool) [] [] <=> T) /\
  ((CL_ErasedEqs : CL_Expr list -> CL_Expr list -> bool) ((a:CL_Expr) :: (ass:CL_Expr list))
     ((b:CL_Expr) :: (bs:CL_Expr list)) <=>
     CL_Expr_ErasedEq a b /\ CL_ErasedEqs ass bs) /\
  ((CL_ErasedEqs : CL_Expr list -> CL_Expr list -> bool) _ _ <=> F)
End

(* Lean: ConLeche.targetParamsDefEq_congr  Verify_Inductives_ClassMatchRun.lean:217 *)
Theorem CL_targetParamsDefEq_congr:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (d:num) (absM:CL_Expr -> CL_Expr) (pfvs:CL_Expr list) (ass:CL_Expr list) (bs:CL_Expr list) (bs':CL_Expr list).
    CL_ErasedEqs bs bs' ==>
    CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs =
      CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs'
Proof
  rpt gen_tac >> MAP_EVERY qid_spec_tac [`bs'`, `bs`] >> Induct_on `ass` >>
  Cases_on `bs` >> Cases_on `bs'` >>
  simp [CL_ErasedEqs_def, CL_targetParamsDefEq_CheckM_def] >>
  rpt gen_tac >> strip_tac >>
  drule CL_Expr_ErasedEq_ranges >>
  simp [GSYM CL_Expr_fvarB_eq, GSYM CL_Expr_bvarB_eq] >>
  strip_tac >> res_tac >> simp [] >>
  IF_CASES_TAC >> fs [] >>
  imp_res_tac CL_targetCanonParams_eq_of_erasedEq >> fs []
QED

(* Lean: ConLeche.targetClassMatch_congr  Verify_Inductives_ClassMatchRun.lean:235 *)
Theorem CL_targetClassMatch_congr:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (lvls:CL_Level list) (ds:CL_Expr list) (eds:CL_Expr list) (eds':CL_Expr list).
    CL_ErasedEqs eds eds' ==>
    CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds lvls eds =
      CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds lvls eds'
Proof
  simp [CL_targetClassMatch_CheckM_def] >> metis_tac [CL_targetParamsDefEq_congr]
QED

(* Lean: ConLeche.targetMajorNfs_mem  Verify_Inductives_ClassMatchRun.lean:245 *)
Theorem CL_targetMajorNfs_mem:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (ctors:(CL_ConstantVal # num) list) (es:CL_NestCtorNf list) (nfs:CL_NestCtorNf list).
    CL_targetMajorNfs_CheckM ops env p formerTys pfvs us ds ctors es = CL_Except_ok nfs ==>
    (!(e:CL_NestCtorNf).
       MEM e es ==>
       EXISTS (\(x:CL_ConstantVal # num). (FST x).name = e.ctor) ctors ==>
       CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds e.lvls e.ds = CL_Except_ok T ==>
       MEM e nfs)
Proof
  rpt gen_tac >> qid_spec_tac `nfs` >> Induct_on `es` >>
  simp [CL_targetMajorNfs_CheckM_def, CL_Except_bind_ok] >>
  (rpt strip_tac >- gvs [CL_Except_bind_simps]) >>
  `MEM e rest` by
    (qpat_x_assum `!nfs. _` (qspec_then `rest` mp_tac) >>
     simp [] >> disch_then (qspec_then `e` mp_tac) >> simp []) >>
  Cases_on `EXISTS (\x. (FST x).name = h.ctor) ctors` >>
  gvs [CL_Except_bind_ok, AllCaseEqs()]
QED

(* Lean: ConLeche.isEquivList_self  Verify_Inductives_ClassMatchRun.lean:283 *)
Theorem CL_isEquivList_self:
  !(us:CL_Level list). CL_Level_isEquivList us us = SOME T
Proof
  Induct >> simp [CL_Level_isEquivList_def, CL_Level_isEquiv_of_beq]
QED
