Theory CL3_Model_NatEqs_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst
  CLT_Kernel_Level CLT_Verify_Denote CLT3_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Verify_Level
  CL_Verify_Denote_Closed_1 CLT_Semantics_Interp CLT_Kernel_Basis_Names CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_Semantics_Sat CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_SubstConst_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_substConst0  Model_NatEqs.lean:639 *)
Theorem CL_Model_denote_substConst0:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (c0:CL_ConstantInfo) (c:CL_Name) (v:CL_Expr) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_ConstantInfo_name c0 = c ==>
    CL_Env_findQ env c = NONE ==>
    (CL_ConstantInfo_toConstantVal c0).levelParams = [] ==>
    (!(n:CL_Name) (psi':CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi') k = acval n psi') ==>
    (!(k:num). CL_Term_Term_liftN 1 (A psi) k = A psi) ==>
    CL_Verify_denote acval env psi 0 v = SOME (A psi) ==>
    ~CL_Expr_hasFvar v ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_shallowE e ==>
       CL_Verify_denote (CL_Verify_acvalWith acval c A)
         <| consts := (c0 :: env.consts) ; tables := env.tables |>
         psi
         d
         e =
         CL_Verify_denote acval env psi d (CL_Expr_substConst0 c v e))
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >>
  `CL_Verify_denote acval env psi d v = SOME (A psi)` by
    metis_tac [CL_Verify_denote_depth_of_closed] >>
  `!n. CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> n =
       if n = c then SOME c0 else CL_Env_findQ env n` by
    simp [CL_Env_findQ_def, FIND_thm, EQ_SYM_EQ] >>
  Induct_on `e` >>
  simp [CL_Verify_shallowE_def, CL_Expr_substConst0_def,
        CL_Verify_denote_sort, CL_Verify_denote_fvar, CL_Verify_denote_app] >>
  rpt strip_tac >>
  rename1 `CL_Expr_const n us` >>
  Cases_on `n = c` >> Cases_on `us = []` >>
  gvs [CL_Verify_denote_def, CL_Verify_acvalWith_def, CL_Model_substFn_nil] >>
  CASE_TAC >> simp []
QED

(* Lean: ConLeche.Model.natArg_of_bin  Model_NatEqs.lean:717 *)
Theorem CL_Model_natArg_of_bin:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (x:CL_Expr) (y:CL_Expr).
          CL_Model_NatBinHead L env m psi f (\(rho:num -> 'V). CL_Semantics_interp L rho (m CL_natName psi)) ==>
          CL_Model_NatArg L env m psi x ==>
          CL_Model_NatArg L env m psi y ==>
          CL_Model_NatArg L env m psi (CL_Expr_app (CL_Expr_app f x) y)))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_NatBinHead _ _ _ _ _ _` (fn head =>
    let val [l,env,m,psi,f,cod] = snd (strip_comb (concl head))
        val app = SPECL [psi,f,mk_var ("x", ``:CL_Expr``), mk_var ("y", ``:CL_Expr``),cod]
          (UNDISCH (SPECL [env,m] (UNDISCH (ISPEC l CL_Model_natBinHead_app))))
    in mp_tac (MP app head) end) >>
  simp [CL_Model_NatArg_def, CL_Model_natLeafV_def, CL_Model_natLeafAV_def]
QED

(* Lean: ConLeche.Model.natArg_of_un  Model_NatEqs.lean:727 *)
Theorem CL_Model_natArg_of_un:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (x:CL_Expr).
          CL_Model_NatUnHead L env m psi f (\(rho:num -> 'V). CL_Semantics_interp L rho (m CL_natName psi)) ==>
          CL_Model_NatArg L env m psi x ==>
          CL_Model_NatArg L env m psi (CL_Expr_app f x)))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_NatUnHead _ _ _ _ _ _` (fn head =>
    let val [l,env,m,psi,f,cod] = snd (strip_comb (concl head))
        val app = SPECL [psi,f,mk_var ("x", ``:CL_Expr``),cod]
          (UNDISCH (SPECL [env,m] (UNDISCH (ISPEC l CL_Model_natUnHead_app))))
    in mp_tac (MP app head) end) >>
  simp [CL_Model_NatArg_def, CL_Model_natLeafV_def, CL_Model_natLeafAV_def]
QED

(* Lean: ConLeche.Model.NatArg.package  Model_NatEqs.lean:737 *)
Theorem CL_Model_NatArg_package:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (e:CL_Expr).
          CL_Model_NatArg L env m psi e ==>
          (?(ea:CL_Term_Term).
             CL_Verify_denote m env psi 2 e = SOME ea /\
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (CL_Model_natCtx2 L env m psi) rho ==>
                CL_Semantics_WellDenoted L rho ea /\
                L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho (m CL_natName psi))))))
Proof
  simp [CL_Model_NatArg_def, CL_Model_natLeafV_def, CL_Model_natLeafAV_def]
QED
