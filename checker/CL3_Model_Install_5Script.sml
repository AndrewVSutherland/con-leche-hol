Theory CL3_Model_Install_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Model_Env_Laws CLT_Semantics_Interp CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Kernel_Basis CL_Kernel_Name_1 CLT_Kernel_Level CLT_Verify_Level
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Level_1 CL3_Verify_Extend_Sibs_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
val _ = computeLib.add_funs [CL_Char_ofNatAux_eq_compute, ZIP_def];

(* Lean: ConLeche.Model.pinCopy_self  Model_Install.lean:162 *)
Theorem CL_Model_pinCopy_self:
  !(n:CL_Name). MEM n CL_reservedBasisNames ==> CL_Verify_PinCopy (CL_pinnedInfo n) (CL_pinnedInfo n)
Proof
  simp [CL_reservedBasisNames_def] >> rpt strip_tac >> gvs [] >>
  EVAL_TAC
QED

Theorem install_findQ_cons:
  !(env:CL_Env) c n.
    CL_Env_findQ <|consts := c :: env.consts; tables := env.tables|> n =
      (if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n)
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.basisPinnedTT_consFresh  Model_Install.lean:170 *)
Theorem CL_Model_basisPinnedTT_consFresh:
  !(env:CL_Env) (cval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (cval':CL_Name -> (CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo).
    CL_Verify_BasisPinnedTT env cval ==>
    CL_RecCtorsStored env ==>
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    (!(n:CL_Name). n <> CL_ConstantInfo_name c0 ==> cval n = cval' n) ==>
    (MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
     CL_Verify_PinCopy c0 (CL_pinnedInfo (CL_ConstantInfo_name c0)) /\
     CL_Verify_PinLinked <| consts := (c0 :: env.consts) ; tables := env.tables |> (CL_ConstantInfo_name c0)
       c0 /\
     (!(psi:CL_Name -> num) (t:CL_Term_Term).
        CL_Verify_pinnedStructT (CL_ConstantInfo_name c0)
          (CL_Verify_pinVal
             (CL_ConstantInfo_toConstantVal (CL_pinnedInfo (CL_ConstantInfo_name c0))).levelParams
             (CL_ConstantInfo_toConstantVal c0).levelParams
             psi) =
          SOME t ==>
        cval' (CL_ConstantInfo_name c0) psi = t)) ==>
    CL_Verify_BasisPinnedTT <| consts := (c0 :: env.consts) ; tables := env.tables |> cval'
Proof
  rpt gen_tac >> rpt disch_tac >>
  simp [CL_Verify_BasisPinnedTT_def, install_findQ_cons] >>
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_ConstantInfo_name c0 = n` >> gvs []
  >> qpat_x_assum `CL_Verify_BasisPinnedTT env cval`
       (qspecl_then [`n`, `ci`] mp_tac o REWRITE_RULE [CL_Verify_BasisPinnedTT_def]) >> simp [] >> strip_tac
  >> rpt conj_tac
  >> fs [CL_Verify_PinLinked_def, CL_RecCtorsStored_def, install_findQ_cons] >>
      rpt strip_tac >>
      `CL_ConstantInfo_name c0 <> rl.ctor` by metis_tac [option_CLAUSES] >>
      fs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.ConsHead  Model_Install.lean:213 *)
Definition CL_Model_ConsHead_def:
  CL_Model_ConsHead (env:CL_Env) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) <=>
    CL_EnvWF <| consts := (c0 :: env.consts) ; tables := env.tables |> /\
    (!(psi:CL_Name -> num). CL_Term_Term_Closed (A psi)) /\
    (MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
     CL_Verify_PinCopy c0 (CL_pinnedInfo (CL_ConstantInfo_name c0)) /\
     CL_Verify_PinLinked <| consts := (c0 :: env.consts) ; tables := env.tables |> (CL_ConstantInfo_name c0)
       c0 /\
     (!(psi:CL_Name -> num) (t:CL_Term_Term).
        CL_Verify_pinnedStructT (CL_ConstantInfo_name c0)
          (CL_Verify_pinVal
             (CL_ConstantInfo_toConstantVal (CL_pinnedInfo (CL_ConstantInfo_name c0))).levelParams
             (CL_ConstantInfo_toConstantVal c0).levelParams
             psi) =
          SOME t ==>
        A psi = t)) /\
    (!(cvR:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cvR mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT))))
End

Theorem install_substFn_param_self:
  !phi ks. CL_Level_substFn phi ks (MAP CL_Level_param ks) = phi
Proof
  rw [FUN_EQ_THM] >> Induct_on `ks` >>
  simp [CL_Level_substFn_def, CL_Level_eval_def] >> rw []
QED

(* Lean: ConLeche.Model.ConsHead.ofBasis  Model_Install.lean:239 *)
Theorem CL_Model_ConsHead_ofBasis:
  !(env:CL_Env) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_EnvWF <| consts := (c0 :: env.consts) ; tables := env.tables |> ==>
    (!(psi:CL_Name -> num). CL_Term_Term_Closed (A psi)) ==>
    c0 = CL_pinnedInfo (CL_ConstantInfo_name c0) ==>
    (!(psi:CL_Name -> num) (t:CL_Term_Term).
       CL_Verify_pinnedStructT (CL_ConstantInfo_name c0) psi = SOME t ==> A psi = t) ==>
    (!(cvR:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cvR mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
             (r.fire = CL_RecRuleFire_plain ==>
              CL_ConstantInfo_ctorInfo cvj cnP cnF iT = CL_pinnedInfo r.ctor)))) ==>
    CL_Model_ConsHead env c0 A
Proof
  rpt gen_tac >> rpt disch_tac >>
  simp [CL_Model_ConsHead_def] >> conj_tac
  >- (strip_tac >> rpt conj_tac
      >- metis_tac [CL_Model_pinCopy_self]
      >- (PURE_REWRITE_TAC [CL_Verify_PinLinked_def, install_findQ_cons] >>
          rpt (gen_tac ORELSE disch_tac) >>
          `CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` by
            (Cases_on `CL_ConstantInfo_name c0 = rl.ctor` >> fs []) >>
          `CL_ConstantInfo_ctorInfo cvj cnP cnF TT = CL_pinnedInfo rl.ctor` by
            metis_tac [SOME_11] >>
          `CL_ConstantInfo_toConstantVal (CL_pinnedInfo rl.ctor) = cvj` by
            metis_tac [CL_ConstantInfo_toConstantVal_def] >>
          `CL_ConstantInfo_toConstantVal (CL_pinnedInfo (CL_ConstantInfo_name c0)) = cv` by
            metis_tac [CL_ConstantInfo_toConstantVal_def] >>
          pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >> REFL_TAC)
      >- (rpt gen_tac >>
          `CL_ConstantInfo_toConstantVal (CL_pinnedInfo (CL_ConstantInfo_name c0)) =
           CL_ConstantInfo_toConstantVal c0` by metis_tac [] >>
          fs [CL_Verify_pinVal_def, install_substFn_param_self]))
  >- metis_tac []
QED

(* Lean: ConLeche.Model.ConsHead.ofFresh  Model_Install.lean:282 *)
Theorem CL_Model_ConsHead_ofFresh:
  !(env:CL_Env) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_EnvWF <| consts := (c0 :: env.consts) ; tables := env.tables |> ==>
    (!(psi:CL_Name -> num). CL_Term_Term_Closed (A psi)) ==>
    ~MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
    (!(cvR:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cvR mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
    CL_Model_ConsHead env c0 A
Proof
  simp [CL_Model_ConsHead_def]
QED

(* Lean: ConLeche.Model.acvalWith_wellDenoted  Model_Install.lean:299 *)
Theorem CL_Model_acvalWith_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term).
       (!(m:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (acval m psi)) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
       (!(m:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_WellDenoted L rho (CL_Verify_acvalWith acval n A m psi)))
Proof
  rpt strip_tac >> Cases_on `m = n` >> fs [CL_Verify_acvalWith_def]
QED

(* Lean: ConLeche.Model.coreCons  Model_Install.lean:316 *)
Definition CL_Model_coreCons_def:
  (CL_Model_coreCons : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_ConstantInfo -> ((CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (c0:CL_ConstantInfo)
    (A:(CL_Name -> num) -> CL_Term_Term) =
    CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A
End
