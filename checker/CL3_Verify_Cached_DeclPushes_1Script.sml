Theory CL3_Verify_Cached_DeclPushes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CheckerC CLT3_Cached_IndBlock
  CLT3_Cached_IndPass CLT3_Cached_IndRec CLT3_Cached_Justify CLT3_Cached_ParsedC CLT3_Cached_StateC
  CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_CheckerBase CLT3_Kernel_DeclCheck CLT3_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_NatOpPinSet CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Cached_Decls_1 CL3_Cached_Decls_2 CL3_Cached_Decls_3 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Yields  Verify_Cached_DeclPushes.lean:38 *)
Definition CL_Cached_Yields_def:
  (CL_Cached_Yields : (CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) -> ('alpha -> bool) -> bool)
    (m:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    (P:'alpha -> bool) <=>
    !(s:CL_Cached_CState) (a:'alpha) (s':CL_Cached_CState). m s = CL_Except_ok (a, s') ==> P a
End

(* Lean: ConLeche.Cached.Yields.mono  Verify_Cached_DeclPushes.lean:42 *)
Theorem CL_Cached_Yields_mono:
  !(m:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (P:'alpha -> bool) (Q:'alpha -> bool).
    CL_Cached_Yields m P ==> (!(a:'alpha). P a ==> Q a) ==> CL_Cached_Yields m Q
Proof
  simp [CL_Cached_Yields_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.Yields.pure  Verify_Cached_DeclPushes.lean:46 *)
Theorem CL_Cached_Yields_pure:
  !(a:'alpha) (P:'alpha -> bool). P a ==> CL_Cached_Yields (CL_StateT_pure a) P
Proof
  simp [CL_Cached_Yields_def, CL_StateT_pure_apply]
QED

(* Lean: ConLeche.Cached.Yields.const  Verify_Cached_DeclPushes.lean:52 *)
Theorem CL_Cached_Yields_const:
  !(m:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (Q:bool).
    Q ==> CL_Cached_Yields m (\(x:'alpha). Q)
Proof
  simp [CL_Cached_Yields_def]
QED

(* Lean: ConLeche.Cached.Yields.ofThrow  Verify_Cached_DeclPushes.lean:56 *)
Theorem CL_Cached_Yields_ofThrow:
  !(e:CL_CheckError) (P:'alpha -> bool). CL_Cached_Yields (CL_StateT_throw e) P
Proof
  simp [CL_Cached_Yields_def, CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.Yields.bind  Verify_Cached_DeclPushes.lean:60 *)
Theorem CL_Cached_Yields_bind:
  !(m:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (f:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (P:'beta -> bool).
    (!(a:'alpha). CL_Cached_Yields (f a) P) ==> CL_Cached_Yields (CL_StateT_bind m f) P
Proof
  simp [CL_Cached_Yields_def, CL_StateT_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.Cached.Yields.bind'  Verify_Cached_DeclPushes.lean:73 *)
Theorem CL_Cached_Yields_bind':
  !(m:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (f:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (Q:'alpha -> bool) (P:'beta -> bool).
    CL_Cached_Yields m Q ==>
    (!(a:'alpha). Q a ==> CL_Cached_Yields (f a) P) ==>
    CL_Cached_Yields (CL_StateT_bind m f) P
Proof
  simp [CL_Cached_Yields_def, CL_StateT_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.Cached.Yields.letFun  Verify_Cached_DeclPushes.lean:85 *)
Theorem CL_Cached_Yields_letFun:
  !(v:'beta) (f:'beta -> CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (P:'alpha -> bool).
    CL_Cached_Yields (f v) P ==> CL_Cached_Yields (let x = v in f x) P
Proof
  simp []
QED

(* Lean: ConLeche.Cached.Yields.ofThrowBind  Verify_Cached_DeclPushes.lean:92 *)
Theorem CL_Cached_Yields_ofThrowBind:
  !(e:CL_CheckError) (f:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (P:'beta -> bool).
    CL_Cached_Yields (CL_StateT_bind (CL_StateT_throw e) f) P
Proof
  simp [CL_Cached_Yields_def, CL_StateT_bind_ok, CL_StateT_throw_apply]
QED
