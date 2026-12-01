Theory CL3_Model_Inductives_NestPosOut_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Kernel_Name_1 CL_Verify_Subst_1 CL_Verify_Abstract_1 CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Kernel_ExprOps_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3
  CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.erasedEq_nestOcc  Model_Inductives_NestPosOut.lean:26 *)
Theorem CL_Model_erasedEq_nestOcc:
  !(names:CL_Name list) (lo:num) (hi:num) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==> (CL_Expr_nestOcc names lo hi a <=> CL_Expr_nestOcc names lo hi b)
Proof
  ntac 3 gen_tac >> Induct_on `a` >> rpt strip_tac >>
  rename1 `CL_Expr_ErasedEq _ rhs` >> Cases_on `rhs` >>
  gvs [CL_Expr_ErasedEq_def, CL_Expr_nestOcc_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.erasedEq_abstract1_instantiate1  Model_Inductives_NestPosOut.lean:57 *)
Theorem CL_Model_erasedEq_abstract1_instantiate1:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k e ==>
    CL_Expr_ErasedEq (CL_Expr_instantiate1 (CL_Expr_abstract1 e d k) (CL_Expr_fvar d ty) k) e
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Expr_abstract1_def, CL_Expr_instantiate1_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_ErasedEq_def] >>
  rw [] >> gvs [CL_Expr_instantiate1_def, CL_Expr_ErasedEq_def] >>
  intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.nestOcc_abstract1  Model_Inductives_NestPosOut.lean:102 *)
Theorem CL_Model_nestOcc_abstract1:
  !(names:CL_Name list) (lo:num) (hi:num) (d:num).
    ~(lo <= d /\ d < hi) ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_nestOcc names lo hi (CL_Expr_abstract1 e d k) <=> CL_Expr_nestOcc names lo hi e)
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_Expr_abstract1_def, CL_Expr_nestOcc_def] >>
  rw [CL_Expr_nestOcc_def] >> gvs [CL_Expr_nestOcc_def]
QED

Theorem NestPosOut_app_rel:
  !e e'. CL_Expr_ErasedEq e e' ==>
    CL_Expr_ErasedEq (CL_Expr_getAppFn e) (CL_Expr_getAppFn e') /\
    LIST_REL CL_Expr_ErasedEq (CL_Expr_getAppArgs e) (CL_Expr_getAppArgs e')
Proof
  Induct >> rpt gen_tac >> disch_tac >> rename1 `CL_Expr_ErasedEq _ rhs` >>
  Cases_on `rhs` >>
  gvs [CL_Expr_ErasedEq_def, CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def] >>
  irule LIST_REL_APPEND_suff >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.erasedEq_getApp  Model_Inductives_NestPosOut.lean:125 *)
Theorem CL_Model_erasedEq_getApp:
  !(e:CL_Expr) (e':CL_Expr).
    CL_Expr_ErasedEq e e' ==>
    CL_Expr_ErasedEq (CL_Expr_getAppFn e) (CL_Expr_getAppFn e') /\
    LENGTH (CL_Expr_getAppArgs e) = LENGTH (CL_Expr_getAppArgs e') /\
    (!(i:num) (x:CL_Expr) (x':CL_Expr).
       oEL i (CL_Expr_getAppArgs e) = SOME x ==>
       oEL i (CL_Expr_getAppArgs e') = SOME x' ==>
       CL_Expr_ErasedEq x x')
Proof
  rpt gen_tac >> disch_tac >> drule NestPosOut_app_rel >>
  simp [LIST_REL_EL_EQN] >> strip_tac >> simp [] >>
  rpt gen_tac >> simp [oEL_THM] >> rw [] >> gvs []
QED

Theorem NestPosOut_erasedEq_trans:
  !a b c. CL_Expr_ErasedEq a b ==> CL_Expr_ErasedEq b c ==> CL_Expr_ErasedEq a c
Proof
  Induct >> rpt gen_tac >> Cases_on `b` >> Cases_on `c` >>
  gvs [CL_Expr_ErasedEq_def] >> metis_tac []
QED

Theorem NestPosOut_close_bounded:
  !nds d body.
    (!nd. MEM nd nds ==> CL_Expr_looseBVarsBounded 0 nd) ==>
    CL_Expr_looseBVarsBounded 0 body ==>
    CL_Expr_looseBVarsBounded 0 (CL_closeTelescope nds d body)
Proof
  Induct >> simp [CL_closeTelescope_def, CL_Expr_looseBVarsBounded_def,
                  DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  irule (GEN_ALL (SIMP_RULE (srw_ss()) []
    (Q.SPECL [`d`, `e`, `0`] CL_looseBVarsBounded_abstract1))) >> metis_tac []
QED

(* Lean: ConLeche.Model.open_of_erasedEq_closeTelescope  Model_Inductives_NestPosOut.lean:159 *)
Theorem CL_Model_open_of_erasedEq_closeTelescope:
  !(nds:CL_Expr list) (d:num) (body:CL_Expr) (e:CL_Expr).
    (!(p:CL_Expr). MEM p nds ==> CL_Expr_looseBVarsBounded 0 p) ==>
    CL_Expr_looseBVarsBounded 0 body ==>
    CL_Expr_ErasedEq e (CL_closeTelescope nds d body) ==>
    (?(xs:CL_Expr list) (rest:CL_Expr).
       CL_openPisAtFvars (LENGTH nds) e d = SOME (xs, rest) /\
       CL_Expr_ErasedEq rest body /\
       (!(i:num) (x:CL_Expr) (nd:CL_Expr).
          oEL i xs = SOME x ==> oEL i nds = SOME nd ==> CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd))
Proof
  Induct_on `nds`
  >- (simp [CL_closeTelescope_def] >> rpt strip_tac >>
      qexistsl_tac [`[]`, `e`] >> simp [CL_openPisAtFvars_def, oEL_def]) >>
  rpt strip_tac >>
  rename1 `CL_Expr_ErasedEq lhs (CL_closeTelescope (dom::nds) d body)` >>
  Cases_on `lhs` >> fs [CL_closeTelescope_def] >>
  TRY (fs [CL_Expr_ErasedEq_def] >> NO_TAC) >>
  rename1 `CL_Expr_ErasedEq (CL_Expr_forallE a b)
            (CL_Expr_forallE dom (CL_Expr_abstract1 _ _ _))` >>
  fs [CL_Expr_ErasedEq_def, MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
  `CL_Expr_looseBVarsBounded 0 (CL_closeTelescope nds (d+1) body)` by
    (irule NestPosOut_close_bounded >> simp []) >>
  `CL_Expr_ErasedEq (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0)
                    (CL_closeTelescope nds (d+1) body)` by
    (irule NestPosOut_erasedEq_trans >>
     qexists_tac `CL_Expr_instantiate1
       (CL_Expr_abstract1 (CL_closeTelescope nds (d+1) body) d 0)
       (CL_Expr_fvar d dom) 0` >>
     conj_tac
     >- (irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_def]) >>
     irule CL_Model_erasedEq_abstract1_instantiate1 >> simp []) >>
  first_x_assum (qspecl_then
    [`d+1`, `body`, `CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0`] mp_tac) >>
  simp [] >> strip_tac >>
  qexistsl_tac [`CL_Expr_fvar d a :: xs`, `rest`] >>
  simp [CL_openPisAtFvars_def] >>
  Cases >> simp [oEL_def, CL_Expr_fvarTypeD_def] >> metis_tac []
QED
