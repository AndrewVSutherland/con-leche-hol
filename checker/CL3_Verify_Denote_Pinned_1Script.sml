Theory CL3_Verify_Denote_Pinned_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Name CLT_Kernel_Basis_Names
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Pinned
  CLT_Verify_EnvPreds CLT_Verify_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT_Kernel_Basis CLT_Kernel_Basis_Eq CLT_Kernel_Level CL_Verify_Denote_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.PinLinked.mono  Verify_Denote_Pinned.lean:85 *)
Theorem CL_Verify_PinLinked_mono:
  !(env:CL_Env) (env':CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Verify_PinLinked env n ci ==>
    (!(x:CL_Name) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
       CL_Env_findQ env' x = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
       CL_Env_findQ env x = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)) ==>
    CL_Verify_PinLinked env' n ci
Proof
  rw [CL_Verify_PinLinked_def] >> metis_tac []
QED

(* Lean: ConLeche.Verify.eqLp  Verify_Denote_Pinned.lean:123 *)
Definition CL_Verify_eqLp_def:
  (CL_Verify_eqLp : CL_Env -> CL_Name) (env:CL_Env) =
    case CL_Env_findQ env CL_eqName of
      SOME (ci:CL_ConstantInfo) =>
          CL_List_headD (CL_ConstantInfo_toConstantVal ci).levelParams CL_instInhabitedName
    | NONE => CL_instInhabitedName
End

(* Lean: ConLeche.Verify.EqStored  Verify_Denote_Pinned.lean:129 *)
Definition CL_Verify_EqStored_def:
  (CL_Verify_EqStored : CL_Env -> bool) (env:CL_Env) <=>
    ?(ci:CL_ConstantInfo).
      CL_Env_findQ env CL_eqName = SOME ci /\
      (CL_ConstantInfo_toConstantVal ci).levelParams = [CL_Verify_eqLp env]
End

(* Lean: ConLeche.Verify.eqCopy_not_rec  Verify_Denote_Pinned.lean:133 *)
Theorem CL_Verify_eqCopy_not_rec:
  !(ci:CL_ConstantInfo).
    CL_Verify_PinCopy ci (CL_pinnedInfo CL_eqName) ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       ci <> CL_ConstantInfo_recInfo cv mI rP isK rules)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  fs [CL_Verify_PinCopy_def, CL_pinnedInfo_def, CL_eqI_def,
      CL_ConstantInfo_atLps_def]
QED

(* Lean: ConLeche.Verify.BasisPinnedTT.eqStored  Verify_Denote_Pinned.lean:143 *)
Theorem CL_Verify_BasisPinnedTT_eqStored:
  !(env:CL_Env) (cval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Verify_BasisPinnedTT env cval ==> IS_SOME (CL_Env_findQ env CL_eqName) ==> CL_Verify_EqStored env
Proof
  rw [CL_Verify_BasisPinnedTT_def, CL_Verify_EqStored_def] >>
  Cases_on `CL_Env_findQ env CL_eqName` >> fs [] >>
  first_x_assum (qspecl_then [`CL_eqName`, `x`] mp_tac) >>
  simp [CL_reservedBasisNames_def] >>
  simp [CL_Verify_PinCopy_def, CL_pinnedInfo_def, CL_eqI_def, CL_eqA_def,
        CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
  simp [CL_Verify_eqLp_def] >>
  Cases_on `(CL_ConstantInfo_toConstantVal x).levelParams` >>
  gvs [CL_List_headD_def]
QED

(* Lean: ConLeche.Verify.denote_eqConst  Verify_Denote_Pinned.lean:154 *)
Theorem CL_Verify_denote_eqConst:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env).
    CL_Verify_EqStored env ==>
    (!(psi:CL_Name -> num) (d:num) (l:CL_Level).
       CL_Verify_denote acval env psi d (CL_Expr_const CL_eqName [l]) =
         SOME (acval CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [l])))
Proof
  rw [CL_Verify_EqStored_def] >>
  qspecl_then [`env`, `psi`, `acval`, `d`, `CL_eqName`, `[l]`, `ci`]
    mp_tac CL_Verify_denote_const >> simp []
QED

(* Lean: ConLeche.Verify.BasisPinnedTT.empty  Verify_Denote_Pinned.lean:164 *)
Theorem CL_Verify_BasisPinnedTT_empty:
  !(cval:CL_Name -> (CL_Name -> num) -> CL_Term_Term). CL_Verify_BasisPinnedTT CL_Env_empty cval
Proof
  simp [CL_Verify_BasisPinnedTT_def, CL_Env_findQ_def, CL_Env_empty_def, FIND_thm]
QED
