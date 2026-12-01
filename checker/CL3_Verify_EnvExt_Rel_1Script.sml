Theory CL3_Verify_EnvExt_Rel_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1
  CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.Rel  Verify_EnvExt_Rel.lean:19 *)
Definition CL_Verify_Rel_def:
  (CL_Verify_Rel : ('alpha -> bool) -> (CL_CheckError, 'alpha) CL_Except -> (CL_CheckError, 'alpha) CL_Except -> bool)
    (P:'alpha -> bool)
    (x2:(CL_CheckError, 'alpha) CL_Except)
    (x1:(CL_CheckError, 'alpha) CL_Except) <=>
    x2 = x1 /\ (!(y:'alpha). x1 = CL_Except_ok y ==> P y)
End

(* Lean: ConLeche.Verify.TT  Verify_EnvExt_Rel.lean:23 *)
Definition CL_Verify_TT_def:
  (CL_Verify_TT : 'alpha -> bool) (x:'alpha) <=> T
End

(* Lean: ConLeche.Verify.Rel.ok  Verify_EnvExt_Rel.lean:30 *)
Theorem CL_Verify_Rel_ok:
  !(P:'alpha -> bool) (a:'alpha). P a ==> CL_Verify_Rel P (CL_Except_ok a) (CL_Except_ok a)
Proof
  simp [CL_Verify_Rel_def]
QED

(* Lean: ConLeche.Verify.Rel.err  Verify_EnvExt_Rel.lean:35 *)
Theorem CL_Verify_Rel_err:
  !(P:'alpha -> bool) (e:CL_CheckError). CL_Verify_Rel P (CL_Except_error e) (CL_Except_error e)
Proof
  simp [CL_Verify_Rel_def]
QED

(* Lean: ConLeche.Verify.Rel.triv  Verify_EnvExt_Rel.lean:38 *)
Theorem CL_Verify_Rel_triv:
  !(x:(CL_CheckError, 'alpha) CL_Except). CL_Verify_Rel CL_Verify_TT x x
Proof
  simp [CL_Verify_Rel_def, CL_Verify_TT_def]
QED

(* Lean: ConLeche.Verify.Rel.bind  Verify_EnvExt_Rel.lean:40 *)
Theorem CL_Verify_Rel_bind:
  !(P:'alpha -> bool) (Q:'beta -> bool) (x2:(CL_CheckError, 'beta) CL_Except) (x1:(CL_CheckError, 'beta) CL_Except) (k2:'beta -> (CL_CheckError, 'alpha) CL_Except) (k1:'beta -> (CL_CheckError, 'alpha) CL_Except).
    CL_Verify_Rel Q x2 x1 ==>
    (!(y:'beta). Q y ==> CL_Verify_Rel P (k2 y) (k1 y)) ==>
    CL_Verify_Rel P (CL_Except_bind x2 k2) (CL_Except_bind x1 k1)
Proof
  rpt gen_tac >> strip_tac >> gvs [CL_Verify_Rel_def] >>
  Cases_on `x1` >> simp [CL_Except_bind_simps] >> metis_tac []
QED

(* Lean: ConLeche.Verify.Rel.ite  Verify_EnvExt_Rel.lean:49 *)
Theorem CL_Verify_Rel_ite:
  !(P:'alpha -> bool) (c:bool) (a2:(CL_CheckError, 'alpha) CL_Except) (a1:(CL_CheckError, 'alpha) CL_Except) (b2:(CL_CheckError, 'alpha) CL_Except) (b1:(CL_CheckError, 'alpha) CL_Except).
    (c ==> CL_Verify_Rel P a2 a1) ==>
    (~c ==> CL_Verify_Rel P b2 b1) ==>
    CL_Verify_Rel P (if c then a2 else b2) (if c then a1 else b1)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.Verify.Rel.iteB  Verify_EnvExt_Rel.lean:56 *)
Theorem CL_Verify_Rel_iteB:
  !(P:'alpha -> bool) (b:bool) (a2:(CL_CheckError, 'alpha) CL_Except) (a1:(CL_CheckError, 'alpha) CL_Except) (b2:(CL_CheckError, 'alpha) CL_Except) (b1:(CL_CheckError, 'alpha) CL_Except).
    (b ==> CL_Verify_Rel P a2 a1) ==>
    (~b ==> CL_Verify_Rel P b2 b1) ==>
    CL_Verify_Rel P (if b then a2 else b2) (if b then a1 else b1)
Proof
  ACCEPT_TAC CL_Verify_Rel_ite
QED

(* Lean: ConLeche.Verify.KR  Verify_EnvExt_Rel.lean:66 *)
Definition CL_Verify_KR_def:
  CL_Verify_KR (env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM) <=>
    (!(c:bool) (d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (r2.whnfCore c d e) (r1.whnfCore c d e)) /\
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (r2.whnf d e) (r1.whnf d e)) /\
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (r2.infer d e) (r1.infer d e)) /\
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==> CL_Verify_Rel (CL_Verify_Res env1) (r2.inferIO d e) (r1.inferIO d e)) /\
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (r2.defeq d a b) (r1.defeq d a b)) /\
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_Verify_Res env1 b ==>
       CL_Verify_Rel CL_Verify_TT (r2.defeqE d a b) (r1.defeqE d a b))
End

(* Lean: ConLeche.Verify.KR.ioView  Verify_EnvExt_Rel.lean:75 *)
Theorem CL_Verify_KR_ioView:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_KR env1 (CL_CoreFns_ioView_CheckM r2) (CL_CoreFns_ioView_CheckM r1)
Proof
  simp [CL_Verify_KR_def, CL_CoreFns_ioView_CheckM_def]
QED

(* Lean: ConLeche.Verify.res_take  Verify_EnvExt_Rel.lean:87 *)
Theorem CL_Verify_res_take:
  !(env1:CL_Env) (l:CL_Expr list).
    (!(a:CL_Expr). MEM a l ==> CL_Verify_Res env1 a) ==>
    (!(n:num) (a:CL_Expr). MEM a (TAKE n l) ==> CL_Verify_Res env1 a)
Proof
  metis_tac [MEM_TAKE]
QED

(* Lean: ConLeche.Verify.res_drop  Verify_EnvExt_Rel.lean:91 *)
Theorem CL_Verify_res_drop:
  !(env1:CL_Env) (l:CL_Expr list).
    (!(a:CL_Expr). MEM a l ==> CL_Verify_Res env1 a) ==>
    (!(n:num) (a:CL_Expr). MEM a (DROP n l) ==> CL_Verify_Res env1 a)
Proof
  metis_tac [MEM_DROP_IMP]
QED

(* Lean: ConLeche.Verify.res_etaProjs  Verify_EnvExt_Rel.lean:95 *)
Theorem CL_Verify_res_etaProjs:
  !(env1:CL_Env) (TT:CL_Name) (b:CL_Expr).
    IS_SOME (CL_Env_findQ env1 TT) ==>
    CL_Verify_Res env1 b ==>
    (!(nF:num) (a:CL_Expr). MEM a (CL_etaProjs TT b nF) ==> CL_Verify_Res env1 a)
Proof
  rw [CL_etaProjs_def, MEM_MAP, CL_Verify_res_proj] >> gvs [CL_Verify_res_proj]
QED

(* Lean: ConLeche.Verify.defEqList_rel  Verify_EnvExt_Rel.lean:106 *)
Theorem CL_Verify_defEqList_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (ass:CL_Expr list) (bs:CL_Expr list).
       (!(a:CL_Expr). MEM a ass ==> CL_Verify_Res env1 a) ==>
       (!(b:CL_Expr). MEM b bs ==> CL_Verify_Res env1 b) ==>
       CL_Verify_Rel CL_Verify_TT (CL_defEqList_CheckM r2 env2 d ass bs)
         (CL_defEqList_CheckM r1 env1 d ass bs))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ass` >>
  Cases_on `bs` >>
  simp [CL_defEqList_CheckM_def, CL_Verify_Rel_ok, CL_Verify_TT_def] >>
  rpt strip_tac >> irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_TT` >> conj_tac
  >- (Cases >> simp [CL_Verify_Rel_ok, CL_Verify_TT_def] >> metis_tac [])
  >> fs [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.iotaCertsFull_rel  Verify_EnvExt_Rel.lean:117 *)
Theorem CL_Verify_iotaCertsFull_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (ty:CL_Expr) (args:CL_Expr list).
       CL_Verify_Res env1 ty ==>
       (!(a:CL_Expr). MEM a args ==> CL_Verify_Res env1 a) ==>
       CL_Verify_Rel CL_Verify_TT (CL_iotaCertsFull_CheckM r2 env2 d ty args)
         (CL_iotaCertsFull_CheckM r1 env1 d ty args))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `args` >>
  Cases_on `ty` >>
  simp [CL_iotaCertsFull_CheckM_def, CL_Verify_Rel_ok, CL_Verify_TT_def] >>
  rw [CL_Verify_res_forall] >>
  irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_Res env1` >> conj_tac
  >- (rpt strip_tac >> BETA_TAC >> irule CL_Verify_Rel_bind >> qexists_tac `CL_Verify_TT` >> conj_tac
      >- (Cases >> simp [CL_Verify_Rel_ok, CL_Verify_TT_def] >>
          metis_tac [CL_Verify_res_instantiate1])
      >> fs [CL_Verify_KR_def])
  >> fs [CL_Verify_KR_def]
QED

(* Lean: ConLeche.Verify.res_piResidual  Verify_EnvExt_Rel.lean:138 *)
Theorem CL_Verify_res_piResidual:
  !(env1:CL_Env) (t:CL_Expr) (args:CL_Expr list) (r:CL_Expr).
    CL_Verify_Res env1 t ==>
    (!(a:CL_Expr). MEM a args ==> CL_Verify_Res env1 a) ==>
    CL_piResidual t args = SOME r ==>
    CL_Verify_Res env1 r
Proof
  gen_tac >> Induct_on `args` >> Cases_on `t` >>
  simp [CL_piResidual_def] >> rw [CL_Verify_res_forall] >>
  metis_tac [CL_Verify_res_instantiate1]
QED

(* Lean: ConLeche.Verify.iotaIndexOk_rel  Verify_EnvExt_Rel.lean:151 *)
Theorem CL_Verify_iotaIndexOk_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(d:num) (mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list).
       CL_Verify_Res env1 tyCtor ==>
       (!(a:CL_Expr). MEM a margs ==> CL_Verify_Res env1 a) ==>
       (!(a:CL_Expr). MEM a idx ==> CL_Verify_Res env1 a) ==>
       CL_Verify_Rel CL_Verify_TT (CL_iotaIndexOk_CheckM r2 env2 d mI rP cnP tyCtor margs idx)
         (CL_iotaIndexOk_CheckM r1 env1 d mI rP cnP tyCtor margs idx))
Proof
  rpt strip_tac >> Cases_on `mI = rP` >>
  simp [CL_iotaIndexOk_CheckM_def, CL_Verify_Rel_ok, CL_Verify_TT_def] >>
  Cases_on `CL_piResidual tyCtor margs` >>
  simp [CL_Verify_Rel_ok, CL_Verify_TT_def] >>
  irule CL_Verify_defEqList_rel >>
  metis_tac [CL_Verify_res_drop, CL_Verify_res_getAppArgs,
             CL_Verify_res_piResidual]
QED
