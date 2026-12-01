Theory CL3_Verify_Deep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT_Kernel_ExprOps CL3_Verify_Shift_1 CL3_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.bind_rel  Verify_Deep.lean:47 *)
Theorem CL_bind_rel:
  !(x:(CL_CheckError, 'alpha) CL_Except) (x':(CL_CheckError, 'alpha') CL_Except) (g:'alpha -> (CL_CheckError, 'beta) CL_Except) (g':'alpha' -> (CL_CheckError, 'beta') CL_Except) (sigmax:'alpha -> 'alpha') (sigma:'beta -> 'beta').
    x' = CL_Except_map sigmax x ==>
    (!(a:'alpha). x = CL_Except_ok a ==> g' (sigmax a) = CL_Except_map sigma (g a)) ==>
    CL_Except_bind x' g' = CL_Except_map sigma (CL_Except_bind x g)
Proof
  Cases_on `x` >> simp [CL_Except_bind_def, CL_Except_map_def] >> metis_tac []
QED

(* Lean: ConLeche.bind_rel_eq  Verify_Deep.lean:59 *)
Theorem CL_bind_rel_eq:
  !(x:(CL_CheckError, 'alpha) CL_Except) (x':(CL_CheckError, 'alpha) CL_Except) (g:'alpha -> (CL_CheckError, 'beta) CL_Except) (g':'alpha -> (CL_CheckError, 'beta') CL_Except) (sigma:'beta -> 'beta').
    x' = x ==>
    (!(a:'alpha). x = CL_Except_ok a ==> g' a = CL_Except_map sigma (g a)) ==>
    CL_Except_bind x' g' = CL_Except_map sigma (CL_Except_bind x g)
Proof
  Cases_on `x` >> simp [CL_Except_bind_def, CL_Except_map_def] >> metis_tac []
QED

(* Lean: ConLeche.bind_congr  Verify_Deep.lean:70 *)
Theorem CL_bind_congr:
  !(x:(CL_CheckError, 'alpha) CL_Except) (x':(CL_CheckError, 'alpha') CL_Except) (g:'alpha -> (CL_CheckError, 'beta) CL_Except) (g':'alpha' -> (CL_CheckError, 'beta) CL_Except) (sigmax:'alpha -> 'alpha').
    x' = CL_Except_map sigmax x ==>
    (!(a:'alpha). x = CL_Except_ok a ==> g' (sigmax a) = g a) ==>
    CL_Except_bind x' g' = CL_Except_bind x g
Proof
  Cases_on `x` >> simp [CL_Except_bind_def, CL_Except_map_def] >> metis_tac []
QED

(* Lean: ConLeche.bind_congr_eq  Verify_Deep.lean:82 *)
Theorem CL_bind_congr_eq:
  !(x:(CL_CheckError, 'alpha) CL_Except) (x':(CL_CheckError, 'alpha) CL_Except) (g:'alpha -> (CL_CheckError, 'beta) CL_Except) (g':'alpha -> (CL_CheckError, 'beta) CL_Except).
    x' = x ==>
    (!(a:'alpha). x = CL_Except_ok a ==> g' a = g a) ==>
    CL_Except_bind x' g' = CL_Except_bind x g
Proof
  Cases_on `x` >> simp [CL_Except_bind_def] >> metis_tac []
QED

(* Lean: ConLeche.ite_congr'  Verify_Deep.lean:97 *)
Theorem CL_ite_congr':
  !(c:bool) (x:'alpha) (y:'alpha) (x':'alpha) (y':'alpha).
    (c ==> x' = x) ==> (~c ==> y' = y) ==> (if c then x' else y') = (if c then x else y)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.ite_rel  Verify_Deep.lean:105 *)
Theorem CL_ite_rel:
  !(c:bool) (x':(CL_CheckError, 'beta') CL_Except) (y':(CL_CheckError, 'beta') CL_Except) (x:(CL_CheckError, 'beta) CL_Except) (y:(CL_CheckError, 'beta) CL_Except) (sigma:'beta -> 'beta').
    (c ==> x' = CL_Except_map sigma x) ==>
    (~c ==> y' = CL_Except_map sigma y) ==>
    (if c then x' else y') = CL_Except_map sigma (if c then x else y)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.shiftIdx  Verify_Deep.lean:116 *)
Definition CL_shiftIdx_def:
  (CL_shiftIdx : num -> num -> num) (p:num) (i:num) = if p <= i then i + 1 else i
End

(* Lean: ConLeche.shiftTy  Verify_Deep.lean:119 *)
Definition CL_shiftTy_def:
  (CL_shiftTy : num -> num -> CL_Expr -> CL_Expr) (p:num) (i:num) (ty:CL_Expr) =
    if p <= i then CL_Expr_shiftFrom p ty else ty
End

(* Lean: ConLeche.shiftFrom_fvar  Verify_Deep.lean:123 *)
Theorem CL_shiftFrom_fvar:
  !(p:num) (idx:num) (ty:CL_Expr).
    CL_Expr_shiftFrom p (CL_Expr_fvar idx ty) = CL_Expr_fvar (CL_shiftIdx p idx) (CL_shiftTy p idx ty)
Proof
  rw [CL_Expr_shiftFrom_def, CL_shiftIdx_def, CL_shiftTy_def]
QED

(* Lean: ConLeche.shiftIdx_beq  Verify_Deep.lean:131 *)
Theorem CL_shiftIdx_beq:
  !(p:num) (i:num) (j:num). CL_shiftIdx p i = CL_shiftIdx p j <=> i = j
Proof
  rpt gen_tac >> Cases_on `p <= i` >> Cases_on `p <= j` >> fs [CL_shiftIdx_def] >> decide_tac
QED

(* Lean: ConLeche.shiftFrom_fvar_ge  Verify_Deep.lean:139 *)
Theorem CL_ConLeche__shiftFrom_fvar_ge:
  !(p:num) (d:num).
    p <= d ==>
    (!(ty:CL_Expr). CL_Expr_shiftFrom p (CL_Expr_fvar d ty) = CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p ty))
Proof
  simp [CL_shiftFrom_fvar, CL_shiftIdx_def, CL_shiftTy_def]
QED

(* Lean: ConLeche.shiftFrom_app  Verify_Deep.lean:145 *)
Theorem CL_shiftFrom_app:
  !(p:num) (f:CL_Expr) (a:CL_Expr).
    CL_Expr_shiftFrom p (CL_Expr_app f a) = CL_Expr_app (CL_Expr_shiftFrom p f) (CL_Expr_shiftFrom p a)
Proof
  simp [CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.getD_map_shiftFrom  Verify_Deep.lean:150 *)
Theorem CL_getD_map_shiftFrom:
  !(p:num) (l:CL_Expr list) (n:num).
    CL_List_getD (MAP (CL_Expr_shiftFrom p) l) n (CL_Expr_bvar 0) =
      CL_Expr_shiftFrom p (CL_List_getD l n (CL_Expr_bvar 0))
Proof
  gen_tac >> Induct_on `l`
  >- simp [CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_Expr_shiftFrom_def]
  >> Cases_on `n` >> fs [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.isCtorApp_shiftFrom  Verify_Deep.lean:165 *)
Theorem CL_isCtorApp_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr). CL_isCtorApp env (CL_Expr_shiftFrom p e) <=> CL_isCtorApp env e
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  fs [CL_isCtorApp_def, CL_shiftFrom_fvar, CL_Expr_shiftFrom_def,
      CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.isNatSuccApp_shiftFrom  Verify_Deep.lean:174 *)
Theorem CL_isNatSuccApp_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isNatSuccApp (CL_Expr_shiftFrom p e) <=> CL_Expr_isNatSuccApp e
Proof
  Cases_on `e` >> simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_Expr_isNatSuccApp_def] >>
  rename1 `_ <=> CL_Expr_isNatSuccApp (CL_Expr_app f a)` >>
  Cases_on `f` >> simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_Expr_isNatSuccApp_def] >>
  Cases_on `l` >> simp [CL_Expr_isNatSuccApp_def]
QED

(* Lean: ConLeche.rawNatLit?_shiftFrom  Verify_Deep.lean:187 *)
Theorem CL_rawNatLitQ_shiftFrom:
  !(p:num) (e:CL_Expr). CL_rawNatLitQ (CL_Expr_shiftFrom p e) = CL_rawNatLitQ e
Proof
  Cases_on `e` >> simp [CL_shiftFrom_fvar, CL_Expr_shiftFrom_def, CL_rawNatLitQ_def]
QED
