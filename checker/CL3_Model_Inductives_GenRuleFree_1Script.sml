Theory CL3_Model_Inductives_GenRuleFree_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Subst_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.F0  Model_Inductives_GenRuleFree.lean:36 *)
Definition CL_Model_F0_def:
  (CL_Model_F0 : CL_Expr) = CL_Expr_fvar 0 (CL_Expr_sort CL_Level_zero)
End

(* Lean: ConLeche.Model.eraseFVars  Model_Inductives_GenRuleFree.lean:39 *)
Definition CL_Model_eraseFVars_def:
  (CL_Model_eraseFVars : CL_Expr -> CL_Expr) (e:CL_Expr) =
    CL_Expr_replaceFVars (\(x:num). SOME CL_Model_F0) e
End

(* Lean: ConLeche.Model.CBNF  Model_Inductives_GenRuleFree.lean:42 *)
Definition CL_Model_CBNF_def:
  (CL_Model_CBNF : CL_Env -> CL_Expr -> bool) (env:CL_Env) (e:CL_Expr) <=>
    CL_Verify_ConstsBound env (CL_Model_eraseFVars e)
End

(* Lean: ConLeche.Model.eraseFVars_app  Model_Inductives_GenRuleFree.lean:47 *)
Theorem CL_Model_eraseFVars_app:
  !(f:CL_Expr) (a:CL_Expr).
    CL_Model_eraseFVars (CL_Expr_app f a) = CL_Expr_app (CL_Model_eraseFVars f) (CL_Model_eraseFVars a)
Proof
  simp [CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.Model.eraseFVars_instantiate1  Model_Inductives_GenRuleFree.lean:50 *)
Theorem CL_Model_eraseFVars_instantiate1:
  !(v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_eraseFVars (CL_Expr_instantiate1 e v k) =
      CL_Expr_instantiate1 (CL_Model_eraseFVars e) (CL_Model_eraseFVars v) k
Proof
  gen_tac >> Induct_on `e` >>
  gvs [CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def,
        CL_Option_getD_def, CL_Expr_instantiate1_def, CL_Model_F0_def] >>
  rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.Model.eraseFVars_mkAppN  Model_Inductives_GenRuleFree.lean:86 *)
Theorem CL_Model_eraseFVars_mkAppN:
  !(ass:CL_Expr list) (f:CL_Expr).
    CL_Model_eraseFVars (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Model_eraseFVars f) (MAP CL_Model_eraseFVars ass)
Proof
  Induct_on `ass` >> simp [CL_Expr_mkAppN_def, CL_Model_eraseFVars_app]
QED

(* Lean: ConLeche.Model.eraseFVars_getAppArgs  Model_Inductives_GenRuleFree.lean:93 *)
Theorem CL_Model_eraseFVars_getAppArgs:
  !(e:CL_Expr). CL_Expr_getAppArgs (CL_Model_eraseFVars e) = MAP CL_Model_eraseFVars (CL_Expr_getAppArgs e)
Proof
  Induct_on `e` >>
  gvs [CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def, CL_Option_getD_def,
        CL_Model_F0_def, CL_Expr_getAppArgs_def, MAP_APPEND]
QED

(* Lean: ConLeche.Model.constsBound_eraseFVars  Model_Inductives_GenRuleFree.lean:104 *)
Theorem CL_Model_constsBound_eraseFVars:
  !(env:CL_Env) (e:CL_Expr). CL_Verify_ConstsBound env e ==> CL_Model_CBNF env e
Proof
  gen_tac >> Induct_on `e` >>
  gvs [CL_Model_CBNF_def, CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def,
       CL_Option_getD_def, CL_Model_F0_def, CL_Verify_constsBound_fvar,
       CL_Verify_constsBound_sort, CL_Verify_constsBound_app,
       CL_Verify_constsBound_lam, CL_Verify_constsBound_forallE,
       CL_Verify_constsBound_letE, CL_Verify_constsBound_proj] >> metis_tac []
QED

(* Lean: ConLeche.Model.eraseFVars_of_erasedEq  Model_Inductives_GenRuleFree.lean:131 *)
Theorem CL_Model_eraseFVars_of_erasedEq:
  !(a:CL_Expr) (b:CL_Expr). CL_Expr_ErasedEq a b ==> CL_Model_eraseFVars a = CL_Model_eraseFVars b
Proof
  Induct_on `a` >> gen_tac >> Cases_on `b` >>
  gvs [CL_Expr_ErasedEq_def, CL_Model_eraseFVars_def,
       CL_Expr_replaceFVars_def, CL_Option_getD_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CBNF_abstract1  Model_Inductives_GenRuleFree.lean:196 *)
Theorem CL_Model_CBNF_abstract1:
  !(env:CL_Env) (i:num) (e:CL_Expr) (k:num).
    CL_Model_CBNF env (CL_Expr_abstract1 e i k) ==> CL_Model_CBNF env e
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  gvs [CL_Expr_abstract1_def, CL_Model_CBNF_def, CL_Model_eraseFVars_def,
       CL_Expr_replaceFVars_def, CL_Option_getD_def, CL_Model_F0_def,
       CL_Verify_constsBound_fvar, CL_Verify_constsBound_sort,
       CL_Verify_constsBound_app, CL_Verify_constsBound_lam,
       CL_Verify_constsBound_forallE, CL_Verify_constsBound_letE,
       CL_Verify_constsBound_proj] >> metis_tac []
QED

Theorem CBNF_forallE_local[local]:
  CL_Model_CBNF env (CL_Expr_forallE t b) <=>
    CL_Model_CBNF env t /\ CL_Model_CBNF env b
Proof
  simp [CL_Model_CBNF_def, CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def,
        CL_Verify_constsBound_forallE]
QED

(* Lean: ConLeche.Model.CBNF_closeTelescope  Model_Inductives_GenRuleFree.lean:228 *)
Theorem CL_Model_CBNF_closeTelescope:
  !(env:CL_Env) (nds:CL_Expr list) (i:num) (b:CL_Expr).
    CL_Model_CBNF env (CL_closeTelescope nds i b) ==>
    (!(nd:CL_Expr). MEM nd nds ==> CL_Model_CBNF env nd) /\ CL_Model_CBNF env b
Proof
  gen_tac >> Induct_on `nds` >> simp [CL_closeTelescope_def, CBNF_forallE_local] >>
  metis_tac [CL_Model_CBNF_abstract1]
QED

(* Lean: ConLeche.Model.CBNF_mkAppN  Model_Inductives_GenRuleFree.lean:244 *)
Theorem CL_Model_CBNF_mkAppN:
  !(env:CL_Env) (ass:CL_Expr list) (f:CL_Expr).
    CL_Model_CBNF env (CL_Expr_mkAppN f ass) <=>
      CL_Model_CBNF env f /\ (!(a:CL_Expr). MEM a ass ==> CL_Model_CBNF env a)
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  simp [CL_Model_CBNF_def, CL_Model_eraseFVars_app, CL_Verify_constsBound_app] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.eraseFVars_forallE  Model_Inductives_GenRuleFree.lean:259 *)
Theorem CL_Model_eraseFVars_forallE:
  !(t:CL_Expr) (b:CL_Expr).
    CL_Model_eraseFVars (CL_Expr_forallE t b) =
      CL_Expr_forallE (CL_Model_eraseFVars t) (CL_Model_eraseFVars b)
Proof
  simp [CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def]
QED
