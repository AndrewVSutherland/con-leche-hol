Theory CL3_Model_NatEqs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Expr CLT_Verify_Level CLT_Term_Syntax CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CL_Semantics_Kit_1 CLT_Semantics_Sat CLT_Semantics_WellDenoted
  CLT_Verify_Denote CL_Verify_Denote_1 CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Model_Env_Laws
  CL_Verify_EnvGuards_1 CLT_Kernel_CoreDefs CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_2
  CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_1 CLT_SetTheory_Derive_Pt CL_Kernel_Expr_2 CL3_Kernel_CoreDefs_1 CLT_Verify_Denote_VClosed CL_Semantics_Sat_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substFn_nil  Model_NatEqs.lean:57 *)
Theorem CL_Model_substFn_nil:
  !(psi:CL_Name -> num). CL_Level_substFn psi [] [] = psi
Proof
  simp [FUN_EQ_THM, CL_Level_substFn_def]
QED

(* Lean: ConLeche.Model.natLeafAV  Model_NatEqs.lean:64 *)
Definition CL_Model_natLeafAV_def:
  (CL_Model_natLeafAV : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num) =
    m CL_natName psi
End

(* Lean: ConLeche.Model.natLeafV  Model_NatEqs.lean:71 *)
Definition CL_Model_natLeafV_def:
  (CL_Model_natLeafV : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> (num -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num)
    (rho:num -> 'V) =
    CL_Semantics_interp L rho (CL_Model_natLeafAV L env m psi)
End

(* Lean: ConLeche.Model.acval_interp_closed  Model_NatEqs.lean:76 *)
Theorem CL_Model_acval_interp_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(n:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V).
          CL_Semantics_interp L rho (m n psi) = CL_Semantics_interp L rho' (m n psi)))
Proof
  rpt strip_tac >> irule CL_Semantics_interp_closed >>
  fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]
QED

(* Lean: ConLeche.Model.natLeafAV_interp_closed  Model_NatEqs.lean:83 *)
Theorem CL_Model_natLeafAV_interp_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V).
          CL_Semantics_interp L rho (CL_Model_natLeafAV L env m psi) =
            CL_Semantics_interp L rho' (CL_Model_natLeafAV L env m psi)))
Proof
  rw [CL_Model_natLeafAV_def] >> metis_tac [CL_Model_acval_interp_closed]
QED

(* Lean: ConLeche.Model.natCtx2  Model_NatEqs.lean:89 *)
Definition CL_Model_natCtx2_def:
  (CL_Model_natCtx2 : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num) =
    [CL_Model_natLeafAV L env m psi; CL_Model_natLeafAV L env m psi]
End

(* Lean: ConLeche.Model.sat_natCtx2  Model_NatEqs.lean:94 *)
Theorem CL_Model_sat_natCtx2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (x:'V) (y:'V).
          L.Mem x (CL_Model_natLeafV L env m psi rho) ==>
          L.Mem y (CL_Model_natLeafV L env m psi rho) ==>
          CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) (CL_Semantics_cons y (CL_Semantics_cons x rho))))
Proof
  rpt strip_tac >>
  fs [CL_Model_natCtx2_def, CL_Model_natLeafV_def] >>
  irule CL_Semantics_Sat_cons >> simp [] >> conj_tac
  >- (irule CL_Semantics_Sat_cons >> simp [CL_Semantics_Sat_nil]) >>
  `CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Model_natLeafAV L env m psi) =
   CL_Semantics_interp L rho (CL_Model_natLeafAV L env m psi)` by
    metis_tac [CL_Model_natLeafAV_interp_closed] >> simp []
QED

(* Lean: ConLeche.Model.sat_natCtx2_inv  Model_NatEqs.lean:114 *)
Theorem CL_Model_sat_natCtx2_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
          L.Mem (rho 0) (CL_Model_natLeafV L env m psi rho) /\
          L.Mem (rho 1) (CL_Model_natLeafV L env m psi rho)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!i. oEL i (CL_Model_natCtx2 L env m psi) = SOME (CL_Model_natLeafAV L env m psi) ==>
       L.Mem (rho i) (CL_Model_natLeafV L env m psi rho)` by
    (rpt strip_tac >>
     `L.Mem (rho i) (CL_Semantics_interp L (\j. rho (j + i + 1))
                      (CL_Model_natLeafAV L env m psi))` by
       (fs [CL_Semantics_Sat_def] >> metis_tac []) >>
     `CL_Semantics_interp L (\j. rho (j + i + 1)) (CL_Model_natLeafAV L env m psi) =
        CL_Model_natLeafV L env m psi rho` by
       (simp [CL_Model_natLeafV_def] >> metis_tac [CL_Model_natLeafAV_interp_closed]) >>
     metis_tac []) >>
  first_x_assum (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >>
  simp [CL_Model_natCtx2_def, oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.NatArg  Model_NatEqs.lean:132 *)
Definition CL_Model_NatArg_def:
  (CL_Model_NatArg : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Expr -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num)
    (e:CL_Expr) <=>
    ?(ea:CL_Term_Term).
      CL_Verify_denote m env psi 2 e = SOME ea /\
      (!(rho:num -> 'V).
         CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
         CL_Semantics_WellDenoted L rho ea /\
         L.Mem (CL_Semantics_interp L rho ea) (CL_Model_natLeafV L env m psi rho))
End

(* Lean: ConLeche.Model.natArg_var0  Model_NatEqs.lean:139 *)
Theorem CL_Model_natArg_var0:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num). CL_Model_NatArg L env m psi (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))))
Proof
  rw [CL_Model_NatArg_def] >>
  qexists_tac `CL_Term_Term_bvar 1` >>
  simp [CL_Verify_denote_fvar, CL_Semantics_interp_bvar, CL_Semantics_WellDenoted_bvar] >>
  metis_tac [CL_Model_sat_natCtx2_inv]
QED

(* Lean: ConLeche.Model.natArg_var1  Model_NatEqs.lean:147 *)
Theorem CL_Model_natArg_var1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num). CL_Model_NatArg L env m psi (CL_Expr_fvar 1 (CL_Expr_const CL_natName []))))
Proof
  rw [CL_Model_NatArg_def] >>
  qexists_tac `CL_Term_Term_bvar 0` >>
  simp [CL_Verify_denote_fvar, CL_Semantics_interp_bvar, CL_Semantics_WellDenoted_bvar] >>
  metis_tac [CL_Model_sat_natCtx2_inv]
QED

Theorem natLit_denote_heads:
  !env m psi d. CL_natLitSupported env ==>
    CL_Verify_denote m env psi d (CL_Expr_const CL_natZeroName []) =
      SOME (m CL_natZeroName psi) /\
    CL_Verify_denote m env psi d (CL_Expr_const CL_natSuccName []) =
      SOME (m CL_natSuccName psi)
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_natLitSupported_inv) >>
  conj_tac
  >- (qspecl_then [`env`, `psi`, `m`, `d`, `CL_natZeroName`, `[]`,
        `CL_ConstantInfo_ctorInfo cv0 i0 j0 T0`] mp_tac CL_Verify_denote_const >>
      simp [CL_ConstantInfo_toConstantVal_def, CL_Model_substFn_nil]) >>
  qspecl_then [`env`, `psi`, `m`, `d`, `CL_natSuccName`, `[]`,
      `CL_ConstantInfo_ctorInfo cv1 i1 j1 T1`] mp_tac CL_Verify_denote_const >>
  simp [CL_ConstantInfo_toConstantVal_def, CL_Model_substFn_nil]
QED

(* Lean: ConLeche.Model.natArg_zero  Model_NatEqs.lean:155 *)
Theorem CL_Model_natArg_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num).
          CL_Model_NatHeads L env m psi ==>
          CL_natLitSupported env ==>
          CL_Model_NatArg L env m psi (CL_Expr_const CL_natZeroName [])))
Proof
  rw [CL_Model_NatArg_def] >>
  qexists_tac `m CL_natZeroName psi` >>
  simp [natLit_denote_heads] >>
  fs [CL_Model_NatHeads_def, CL_Model_substFn_nil, CL_Model_EnvModel_def,
      CL_Model_natLeafV_def, CL_Model_natLeafAV_def]
QED

Theorem graded_const_piR_app:
  !L rho f a A cod b.
    CL_SetTheory L /\
    CL_Semantics_WellDenoted L rho f /\
    CL_Semantics_WellDenoted L rho a /\
    CL_SetTheory_IsTy L A /\
    L.Mem (CL_Semantics_interp L rho f) (CL_SetModel_piR L b A (\x. cod)) /\
    L.Mem (CL_Semantics_interp L rho a) A /\
    (b = 0 ==> !x. L.Mem x A ==> L.Mem cod (CL_SetTheory_univZero L)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f a)) cod
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app] >> conj_tac
  >- (qspecl_then [`L`, `b`, `A`, `CL_Semantics_interp L rho f`,
        `CL_Semantics_interp L rho a`, `\x. cod`] mp_tac
        CL_SetModel_appliesTo_of_mem_piR >> simp []) >>
  qspecl_then [`L`, `b`, `A`, `CL_Semantics_interp L rho f`,
      `CL_Semantics_interp L rho a`, `\x. cod`] mp_tac CL_SetModel_app_mem_piR >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.natArg_succ  Model_NatEqs.lean:178 *)
Theorem CL_Model_natArg_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num).
          CL_Model_NatHeads L env m psi ==>
          CL_natLitSupported env ==>
          (!(t:CL_Expr).
             CL_Model_NatArg L env m psi t ==>
             CL_Model_NatArg L env m psi (CL_Expr_app (CL_Expr_const CL_natSuccName []) t))))
Proof
  rw [CL_Model_NatArg_def] >>
  rename1 `CL_Verify_denote m env psi 2 t = SOME ta` >>
  qexists_tac `CL_Term_Term_app (m CL_natSuccName psi) ta` >>
  simp [CL_Verify_denote_app, natLit_denote_heads] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`L`, `rho`, `m CL_natSuccName psi`, `ta`,
      `CL_Model_natLeafV L env m psi rho`, `CL_Model_natLeafV L env m psi rho`, `1`]
    irule graded_const_piR_app >>
  fs [CL_Model_NatHeads_def, CL_Model_substFn_nil, CL_Model_EnvModel_def,
      CL_Model_natLeafV_def, CL_Model_natLeafAV_def]
QED

(* Lean: ConLeche.Model.NatBinHead  Model_NatEqs.lean:217 *)
Definition CL_Model_NatBinHead_def:
  (CL_Model_NatBinHead : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Expr -> ((num -> 'V) -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num)
    (f:CL_Expr)
    (codS:(num -> 'V) -> 'V) <=>
    ?(fa:CL_Term_Term).
      CL_Verify_denote m env psi 2 f = SOME fa /\
      (!(rho:num -> 'V).
         CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
         CL_Semantics_WellDenoted L rho fa /\
         CL_SetTheory_IsTy L (CL_Model_natLeafV L env m psi rho) /\
         (?(b1:num) (b2:num).
            L.Mem (CL_Semantics_interp L rho fa)
              (CL_SetModel_piR L b1 (CL_Model_natLeafV L env m psi rho)
                 (\(x:'V). CL_SetModel_piR L b2 (CL_Model_natLeafV L env m psi rho) (\(x1:'V). codS rho))) /\
            (b1 = 0 ==>
             (!(x:'V).
                L.Mem x (CL_Model_natLeafV L env m psi rho) ==>
                L.Mem (CL_SetModel_piR L b2 (CL_Model_natLeafV L env m psi rho) (\(x1:'V). codS rho))
                  (CL_SetTheory_univZero L))) /\
            (b2 = 0 ==>
             (!(x:'V).
                L.Mem x (CL_Model_natLeafV L env m psi rho) ==> L.Mem (codS rho) (CL_SetTheory_univZero L)))))
End

(* Lean: ConLeche.Model.NatUnHead  Model_NatEqs.lean:230 *)
Definition CL_Model_NatUnHead_def:
  (CL_Model_NatUnHead : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Expr -> ((num -> 'V) -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num)
    (f:CL_Expr)
    (codS:(num -> 'V) -> 'V) <=>
    ?(fa:CL_Term_Term).
      CL_Verify_denote m env psi 2 f = SOME fa /\
      (!(rho:num -> 'V).
         CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
         CL_Semantics_WellDenoted L rho fa /\
         CL_SetTheory_IsTy L (CL_Model_natLeafV L env m psi rho) /\
         (?(b1:num).
            L.Mem (CL_Semantics_interp L rho fa)
              (CL_SetModel_piR L b1 (CL_Model_natLeafV L env m psi rho) (\(x:'V). codS rho)) /\
            (b1 = 0 ==>
             (!(x:'V).
                L.Mem x (CL_Model_natLeafV L env m psi rho) ==> L.Mem (codS rho) (CL_SetTheory_univZero L)))))
End

(* Lean: ConLeche.Model.natBinHead_app  Model_NatEqs.lean:240 *)
Theorem CL_Model_natBinHead_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (x:CL_Expr) (y:CL_Expr) (codS:(num -> 'V) -> 'V).
          CL_Model_NatBinHead L env m psi f codS ==>
          CL_Model_NatArg L env m psi x ==>
          CL_Model_NatArg L env m psi y ==>
          (?(ea:CL_Term_Term).
             CL_Verify_denote m env psi 2 (CL_Expr_app (CL_Expr_app f x) y) = SOME ea /\
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
                CL_Semantics_WellDenoted L rho ea /\ L.Mem (CL_Semantics_interp L rho ea) (codS rho)))))
Proof
  rw [CL_Model_NatBinHead_def, CL_Model_NatArg_def] >>
  rename1 `CL_Verify_denote m env psi 2 f = SOME fa` >>
  rename1 `CL_Verify_denote m env psi 2 x = SOME xa` >>
  rename1 `CL_Verify_denote m env psi 2 y = SOME ya` >>
  qexists_tac `CL_Term_Term_app (CL_Term_Term_app fa xa) ya` >>
  simp [CL_Verify_denote_app] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted _ _ fa /\ _`
    (qspec_then `rho` (strip_assume_tac o UNDISCH)) >>
  qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted _ _ xa /\ _`
    (qspec_then `rho` (strip_assume_tac o UNDISCH)) >>
  qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted _ _ ya /\ _`
    (qspec_then `rho` (strip_assume_tac o UNDISCH)) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa xa) /\
   L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app fa xa))
      (CL_SetModel_piR L b2 (CL_Model_natLeafV L env m psi rho) (\x. codS rho))` by
    (qspecl_then [`L`, `rho`, `fa`, `xa`, `CL_Model_natLeafV L env m psi rho`,
        `CL_SetModel_piR L b2 (CL_Model_natLeafV L env m psi rho) (\x. codS rho)`, `b1`]
       irule graded_const_piR_app >> simp [] >> metis_tac []) >>
  qspecl_then [`L`, `rho`, `CL_Term_Term_app fa xa`, `ya`,
      `CL_Model_natLeafV L env m psi rho`, `codS rho`, `b2`]
    irule graded_const_piR_app >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.natUnHead_app  Model_NatEqs.lean:276 *)
Theorem CL_Model_natUnHead_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (x:CL_Expr) (codS:(num -> 'V) -> 'V).
          CL_Model_NatUnHead L env m psi f codS ==>
          CL_Model_NatArg L env m psi x ==>
          (?(ea:CL_Term_Term).
             CL_Verify_denote m env psi 2 (CL_Expr_app f x) = SOME ea /\
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
                CL_Semantics_WellDenoted L rho ea /\ L.Mem (CL_Semantics_interp L rho ea) (codS rho)))))
Proof
  rw [CL_Model_NatUnHead_def, CL_Model_NatArg_def] >>
  rename1 `CL_Verify_denote m env psi 2 f = SOME fa` >>
  rename1 `CL_Verify_denote m env psi 2 x = SOME xa` >>
  qexists_tac `CL_Term_Term_app fa xa` >>
  simp [CL_Verify_denote_app] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted _ _ fa /\ _`
    (qspec_then `rho` (strip_assume_tac o UNDISCH)) >>
  qpat_x_assum `!r. _ ==> CL_Semantics_WellDenoted _ _ xa /\ _`
    (qspec_then `rho` (strip_assume_tac o UNDISCH)) >>
  qspecl_then [`L`, `rho`, `fa`, `xa`, `CL_Model_natLeafV L env m psi rho`, `codS rho`, `b1`]
    irule graded_const_piR_app >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.natOpTyPinned_shape_bin  Model_NatEqs.lean:303 *)
Theorem CL_Model_natOpTyPinned_shape_bin:
  !(env':CL_Env) (c:CL_Name) (ty:CL_Expr).
    ~(c = CL_natPredName) ==>
    CL_natOpTyPinned env' c ty ==>
    (?(cod:CL_Expr).
       ty =
         CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_forallE (CL_Expr_const CL_natName []) cod) /\
       (c = CL_natBeqName \/ c = CL_natBleName ==>
        cod = CL_Expr_const CL_boolName [] /\
        (?(ci:CL_ConstantInfo).
           CL_Env_findQ env' CL_boolName = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = [])) /\
       (~(c = CL_natBeqName \/ c = CL_natBleName) ==> cod = CL_Expr_const CL_natName []))
Proof
  rw [CL_natOpTyPinned_def] >> Cases_on `ty` >> fs [] >>
  Cases_on `C0` >> gvs [CL_natOpCod_def] >>
  Cases_on `c = CL_natBeqName \/ c = CL_natBleName` >> gvs [] >>
  Cases_on `CL_Env_findQ env' CL_boolName` >> gvs [NULL_EQ] >> metis_tac []
QED
