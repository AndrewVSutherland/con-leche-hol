Theory CL3_Model_BasisBlocks_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CL_Verify_Denote_1 CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Verify_Denote_Pinned CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_Level
  CLT_Verify_Denote CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_Term_Subst CL_Term_Subst_1 CL_Semantics_Kit_1
  CLT_Kernel_Level CLT_Kernel_Basis_Nat CLT_Kernel_ExprOps CL3_Model_Env_EnvModel_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Semantics_BasisType_1 CLT_Kernel_Basis_Builder CLT_Term_Const CL_EvalLemmas CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


Theorem basis_subst_self[local]:
  !phi ks. CL_Level_substFn phi ks (MAP CL_Level_param ks) = phi
Proof
  gen_tac >> Induct >> simp [FUN_EQ_THM, CL_Level_substFn_def, CL_Level_eval_def]
  >> rw []
QED

fun with_env th =
  UNDISCH (Q.SPECL [`env`, `m`] (UNDISCH (Q.SPEC `L` th)));

(* Lean: ConLeche.Model.denote_pinned_const  Model_BasisBlocks.lean:50 *)
Theorem CL_Model_denote_pinned_const:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (ci:CL_ConstantInfo) (psi:CL_Name -> num) (ls:CL_Level list).
          ~(CL_ConstantInfo_name c0 = n) ==>
          CL_Env_findQ env n = SOME ci ==>
          MEM n CL_reservedBasisNames ==>
          LENGTH ls = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
          (!(c:CL_Term_BConst) (us:num list).
             CL_Verify_pinnedStructT n
               (CL_Level_substFn psi (CL_ConstantInfo_toConstantVal ci).levelParams ls) =
               SOME (CL_Term_Term_const c us) ==>
             (!(d:num).
                (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams =
                  (CL_ConstantInfo_toConstantVal ci).levelParams ==>
                CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
                  <| consts := (c0 :: env.consts) ; tables := env.tables |>
                  psi
                  d
                  (CL_Expr_const n ls) =
                  SOME (CL_Term_Term_const c us)))))
Proof
  rpt strip_tac
  >> sg `CL_Env_findQ <|consts := c0 :: env.consts; tables := env.tables|> n = SOME ci`
  >- fs [CL_Env_findQ_def, FIND_thm]
  >> qpat_x_assum `CL_Env_findQ <|consts := _; tables := _|> _ = _`
       (fn th => simp [MATCH_MP (SPEC_ALL CL_Verify_denote_const) th])
  >> `n <> CL_ConstantInfo_name c0` by metis_tac []
  >> simp [CL_Verify_acvalWith_def]
  >> `CL_Verify_BasisPinnedTT env m` by fs [CL_Model_EnvModel_def]
  >> fs [CL_Verify_BasisPinnedTT_def]
  >> qpat_x_assum `!n ci. _` (qspecl_then [`n`, `ci`] mp_tac)
  >> simp [CL_Verify_pinVal_def, basis_subst_self]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.interp_liftN_succ_inst  Model_BasisBlocks.lean:81 *)
Theorem CL_Model_interp_liftN_succ_inst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (k:num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Term_Term_inst (CL_Term_Term_liftN (k + 1) e 0) a k) =
         CL_Semantics_interp L (\(i:num). rho (i + k)) e)
Proof
  rw [CL_Semantics_interp_inst, CL_Semantics_interp_liftN]
  >> AP_THM_TAC >> AP_TERM_TAC
  >> simp [FUN_EQ_THM, CL_Semantics_shiftE_def, CL_Semantics_instE_def]
  >> gen_tac
  >> `~(i + (k + 1) < k) /\ i + (k + 1) <> k /\ i + (k + 1) - 1 = i + k`
     by decide_tac
  >> simp []
QED

(* Lean: ConLeche.Model.interp_liftN2_inst1  Model_BasisBlocks.lean:98 *)
Theorem CL_Model_interp_liftN2_inst1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x:'V) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Term_Term_inst (CL_Term_Term_liftN 2 e 0) a 1) =
         CL_Semantics_interp L rho e)
Proof
  rpt strip_tac
  >> first_x_assum (fn th => mp_tac (Q.SPECL [`e`, `a`, `1`, `CL_Semantics_cons x rho`]
       (MATCH_MP CL_Model_interp_liftN_succ_inst th)))
  >> simp [GSYM ADD1, CL_Semantics_cons_def, ETA_AX]
QED

(* Lean: ConLeche.Model.interp_liftN3_inst2  Model_BasisBlocks.lean:103 *)
Theorem CL_Model_interp_liftN3_inst2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x:'V) (y:'V) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho))
         (CL_Term_Term_inst (CL_Term_Term_liftN 3 e 0) a 2) =
         CL_Semantics_interp L rho e)
Proof
  rpt strip_tac
  >> first_x_assum (fn th => mp_tac (Q.SPECL [`e`, `a`, `2`, `CL_Semantics_cons y (CL_Semantics_cons x rho)`]
       (MATCH_MP CL_Model_interp_liftN_succ_inst th)))
  >> simp [DECIDE ``!i:num. i + 2 = SUC (SUC i)``, CL_Semantics_cons_def, ETA_AX]
QED

(* Lean: ConLeche.Model.denote_natA_type  Model_BasisBlocks.lean:124 *)
Theorem CL_Model_denote_natA_type:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
    CL_Verify_denote acval <| consts := (CL_natI :: env.consts) ; tables := env.tables |> psi 0
      (CL_ConstantInfo_toConstantVal CL_natI).type =
      SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_nat [])
Proof
  simp [CL_natI_def, CL_natA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_type1_def, CL_Verify_denote_sort, CL_Level_eval_def,
        CL_Semantics_BConst_typeAV_def]
QED

(* Lean: ConLeche.Model.denote_natLeaf  Model_BasisBlocks.lean:134 *)
Theorem CL_Model_denote_natLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_natName) ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_natName []) =
               SOME (CL_Term_Term_const CL_Term_BConst_nat []))))
Proof
  rpt strip_tac
  >> irule (Q.SPECL [`c0`, `A`, `CL_natName`, `CL_natI`]
             (with_env CL_Model_denote_pinned_const))
  >> gvs [CL_reservedBasisNames_def, CL_Verify_pinnedStructT_def, CL_natI_def,
          CL_natA_def, CL_ConstantInfo_toConstantVal_def, CL_pinnedInfo_def,
          CL_eqName_def, CL_eqReflName_def, CL_natName_def, CL_Str_11]
QED

(* Lean: ConLeche.Model.denote_natZeroA_type  Model_BasisBlocks.lean:143 *)
Theorem CL_Model_denote_natZeroA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natZeroA) A)
            <| consts := (CL_natZeroA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_natZeroA).type =
            SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_natZero [])))
Proof
  rpt strip_tac
  >> `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natZeroA) A)
       <|consts := CL_natZeroA :: env.consts; tables := env.tables|> psi d
       (CL_Expr_const CL_natName []) = SOME (CL_Term_Term_const CL_Term_BConst_nat [])`
      by (irule (with_env CL_Model_denote_natLeaf) >>
          simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
                CL_natZeroA_def, CL_natZeroName_def, CL_natName_def])
  >> `(CL_ConstantInfo_toConstantVal CL_natZeroA).type = CL_Expr_const CL_natName []`
      by simp [CL_ConstantInfo_toConstantVal_def, CL_natZeroA_def, CL_natT_def,
               CL_BasisDSL_cnst_def]
  >> simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_natTyAV_def]
QED

(* Lean: ConLeche.Model.denote_natSuccTy  Model_BasisBlocks.lean:152 *)
Theorem CL_Model_denote_natSuccTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_natName) ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
            <| consts := (c0 :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
            SOME
              (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                 (CL_Term_Term_const CL_Term_BConst_nat []))))
Proof
  rpt strip_tac
  >> `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
       <|consts := c0 :: env.consts; tables := env.tables|> psi d
       (CL_Expr_const CL_natName []) = SOME (CL_Term_Term_const CL_Term_BConst_nat [])`
      by (irule (with_env CL_Model_denote_natLeaf) >> simp [])
  >> simp [CL_natSuccA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_pi_def,
           CL_natT_def, CL_BasisDSL_cnst_def, CL_Verify_denote_forallE,
           CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.denote_natSuccA_type  Model_BasisBlocks.lean:169 *)
Theorem CL_Model_denote_natSuccA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natSuccA) A)
            <| consts := (CL_natSuccA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_natSuccA).type =
            SOME
              (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                 (CL_Term_Term_const CL_Term_BConst_nat []))))
Proof
  rpt strip_tac
  >> irule (with_env CL_Model_denote_natSuccTy)
  >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
           CL_natSuccA_def, CL_natSuccName_def, CL_natName_def]
QED

(* Lean: ConLeche.Model.natSuccA_reading_eq  Model_BasisBlocks.lean:177 *)
Theorem CL_Model_natSuccA_reading_eq:
  CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat []) (CL_Term_Term_const CL_Term_BConst_nat []) =
    CL_Semantics_BConst_typeAV CL_Term_BConst_natSucc []
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_natTyAV_def, CL_Semantics_arrowA_def, CL_Term_Term_lift_def, CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Model.denote_natRec_leaves  Model_BasisBlocks.lean:182 *)
Theorem CL_Model_denote_natRec_leaves:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
               <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_natName []) =
               SOME (CL_Term_Term_const CL_Term_BConst_nat [])) /\
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
               <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_natZeroName []) =
               SOME (CL_Term_Term_const CL_Term_BConst_natZero [])) /\
          (!(d:num).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
               <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_natSuccName []) =
               SOME (CL_Term_Term_const CL_Term_BConst_natSucc []))))
Proof
  rpt strip_tac
  >- (irule (with_env CL_Model_denote_natLeaf)
      >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
               CL_natRecA_def, CL_natName_def])
  >- (irule (Q.SPECL [`CL_natRecA`, `A`, `CL_natZeroName`, `CL_natZeroA`]
                 (with_env CL_Model_denote_pinned_const))
      >> gvs [CL_reservedBasisNames_def, CL_Verify_pinnedStructT_def, CL_pinnedInfo_def,
               CL_natRecA_def, CL_natZeroA_def, CL_ConstantInfo_name_def,
               CL_ConstantInfo_toConstantVal_def, CL_eqName_def, CL_eqReflName_def,
               CL_natZeroName_def, CL_natName_def, CL_Str_11])
  >- (irule (Q.SPECL [`CL_natRecA`, `A`, `CL_natSuccName`, `CL_natSuccA`]
                 (with_env CL_Model_denote_pinned_const))
      >> gvs [CL_reservedBasisNames_def, CL_Verify_pinnedStructT_def, CL_pinnedInfo_def,
               CL_natRecA_def, CL_natSuccA_def, CL_ConstantInfo_name_def,
               CL_ConstantInfo_toConstantVal_def, CL_eqName_def, CL_eqReflName_def,
               CL_natZeroName_def, CL_natSuccName_def, CL_natName_def, CL_Str_11])
QED

(* Lean: ConLeche.Model.denote_natRecA_type  Model_BasisBlocks.lean:205 *)
Theorem CL_Model_denote_natRecA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A)
            <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_natRecA).type =
            SOME
              (CL_Term_Term_pi
                 (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat []) (CL_Term_Term_sort (psi CL_uN)))
                 (CL_Term_Term_pi
                    (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
                    (CL_Term_Term_pi
                       (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                          (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))
                             (CL_Term_Term_app (CL_Term_Term_bvar 3)
                                (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc [])
                                   (CL_Term_Term_bvar 1)))))
                       (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                          (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))))
Proof
  rpt strip_tac
  >> mp_tac (Q.SPECL [`A`, `psi`] (with_env CL_Model_denote_natRec_leaves))
  >> simp [] >> strip_tac
  >> `(CL_ConstantInfo_toConstantVal CL_natRecA).type =
        CL_Expr_forallE
          (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_sort (CL_Level_param CL_uN)))
          (CL_Expr_forallE (CL_Expr_app (CL_Expr_bvar 0) (CL_Expr_const CL_natZeroName []))
            (CL_Expr_forallE
              (CL_Expr_forallE (CL_Expr_const CL_natName [])
                (CL_Expr_forallE (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0))
                  (CL_Expr_app (CL_Expr_bvar 3)
                    (CL_Expr_app (CL_Expr_const CL_natSuccName []) (CL_Expr_bvar 1)))))
              (CL_Expr_forallE (CL_Expr_const CL_natName [])
                (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 0)))))`
     by simp [CL_natRecA_def, CL_ConstantInfo_toConstantVal_def, CL_natRecMotive_def,
              CL_natRecSucc_def, CL_BasisDSL_pi_def, CL_BasisDSL_piI_def,
              CL_natT_def, CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
              CL_BasisDSL_srt_def, CL_BasisDSL_u_def, CL_BasisDSL_uN_def,
              CL_BasisDSL_bn_def, CL_uN_def]
  >> simp [CL_Verify_denote_forallE,
           CL_Verify_denote_app, CL_Verify_denote_fvar, CL_Verify_denote_sort,
           CL_Expr_instantiate1_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.natRecA_reading_eq  Model_BasisBlocks.lean:240 *)
Theorem CL_Model_natRecA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Term_Term_pi
      (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat []) (CL_Term_Term_sort (psi CL_uN)))
      (CL_Term_Term_pi
         (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
         (CL_Term_Term_pi
            (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_pi (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))
                  (CL_Term_Term_app (CL_Term_Term_bvar 3)
                     (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc []) (CL_Term_Term_bvar 1)))))
            (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))) =
      CL_Semantics_BConst_typeAV CL_Term_BConst_natRec [psi CL_uN]
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def, CL_Semantics_natTyAV_def,
        CL_Semantics_natZeroAV_def, CL_Semantics_natSuccAV_def, CL_Term_lv_def,
        CL_Term_Term_lift_def, CL_Term_Term_liftN_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED
