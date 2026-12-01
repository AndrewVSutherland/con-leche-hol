Theory CL3_Model_BasisQuot_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Expr CLT_Kernel_Level CLT_Verify_Level CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Verify_EnvPreds CLT_Kernel_Basis CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Quot CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Verify_Denote_1 CLT_Verify_Denote CLT_Kernel_ExprOps CLT_SetModel_Value
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetModel_Ops CL_Term_Subst_1 CL3_Term_Syntax_1
  CL3_Term_Syntax_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_BasisType_1
  CLT_Kernel_Basis_Builder CL_EvalLemmas CL_Semantics_Interp_1 CLT_Term_Subst CLT_Term_Const CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substFn_one  Model_BasisQuot.lean:69 *)
Theorem CL_Model_substFn_one:
  !(phi:CL_Name -> num) (x:CL_Name) (l:CL_Level). CL_Level_substFn phi [x] [l] x = CL_Level_eval phi l
Proof
  simp [CL_Level_substFn_def]
QED

local
  val name_defs = [CL_eqName_def, CL_eqReflName_def, CL_natName_def,
    CL_natZeroName_def, CL_natSuccName_def, CL_emptyName_def,
    CL_falseName_def, CL_quotName_def, CL_quotMkName_def, CL_Str_11];
in
Theorem basis_quot_names[local]:
  MEM CL_quotName CL_reservedBasisNames /\
  MEM CL_quotMkName CL_reservedBasisNames /\
  CL_pinnedInfo CL_quotName = CL_quotA /\
  CL_pinnedInfo CL_quotMkName = CL_quotMkA /\
  (!psi. CL_Verify_pinnedStructT CL_quotName psi =
         SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])) /\
  (!psi. CL_Verify_pinnedStructT CL_quotMkName psi =
         SOME (CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN])) /\
  CL_quotMkName <> CL_quotName
Proof
  simp (CL_reservedBasisNames_def :: CL_pinnedInfo_def ::
        CL_Verify_pinnedStructT_def :: name_defs)
QED
end

Theorem basis_quot_pin_value[local]:
  CL_Model_EnvModel L env m ==>
  !n ci psi t.
  CL_Env_findQ env n = SOME ci /\
  MEM n CL_reservedBasisNames /\
  CL_Verify_pinnedStructT n
    (CL_Verify_pinVal (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams
       (CL_ConstantInfo_toConstantVal ci).levelParams psi) = SOME t ==>
  m n psi = t
Proof
  simp [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_def] >> metis_tac []
QED

Theorem basis_quot_lps[local]:
  (CL_ConstantInfo_toConstantVal CL_quotA).levelParams = [CL_uN] /\
  (CL_ConstantInfo_toConstantVal CL_quotMkA).levelParams = [CL_uN] /\
  (!x. (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotA [x])).levelParams = [x]) /\
  (!x. (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).levelParams = [x])
Proof
  simp [CL_quotA_def, CL_quotMkA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def]
QED

(* Lean: ConLeche.Model.quotLeafVal  Model_BasisQuot.lean:74 *)
Theorem CL_Model_quotLeafVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(q:CL_Name).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          (!(psi:CL_Name -> num). m CL_quotName psi = CL_Term_Term_const CL_Term_BConst_quot [psi q])))
Proof
  rpt strip_tac >> drule basis_quot_pin_value >>
  disch_then (qspecl_then
    [‘CL_quotName’, ‘CL_ConstantInfo_atLps CL_quotA [q]’, ‘psi’,
     ‘CL_Term_Term_const CL_Term_BConst_quot [psi q]’] irule) >>
  simp [basis_quot_names, basis_quot_lps, CL_Verify_pinVal_def,
        CL_Model_substFn_one, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.quotMkLeafVal  Model_BasisQuot.lean:83 *)
Theorem CL_Model_quotMkLeafVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(x:CL_Name).
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          (!(psi:CL_Name -> num). m CL_quotMkName psi = CL_Term_Term_const CL_Term_BConst_quotMk [psi x])))
Proof
  rpt strip_tac >> drule basis_quot_pin_value >>
  disch_then (qspecl_then
    [‘CL_quotMkName’, ‘CL_ConstantInfo_atLps CL_quotMkA [x]’, ‘psi’,
     ‘CL_Term_Term_const CL_Term_BConst_quotMk [psi x]’] irule) >>
  simp [basis_quot_names, basis_quot_lps, CL_Verify_pinVal_def,
        CL_Model_substFn_one, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.denote_quotLeaf  Model_BasisQuot.lean:92 *)
Theorem CL_Model_denote_quotLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_quotName) ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          (!(d:num) (l:CL_Level).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_quotName [l]) =
               SOME (CL_Term_Term_const CL_Term_BConst_quot [CL_Level_eval psi l]))))
Proof
  rpt strip_tac >>
  ‘!phi. m CL_quotName phi = CL_Term_Term_const CL_Term_BConst_quot [phi q]’ by
    metis_tac [CL_Model_quotLeafVal] >>
  ‘CL_quotName <> CL_ConstantInfo_name c0’ by metis_tac [] >>
  fs [Once CL_Verify_denote_def, CL_Env_findQ_def, FIND_thm,
        basis_quot_lps, CL_Verify_acvalWith_def, CL_Model_substFn_one]
QED

(* Lean: ConLeche.Model.denote_quotMkLeaf  Model_BasisQuot.lean:105 *)
Theorem CL_Model_denote_quotMkLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (x:CL_Name) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_quotMkName) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          (!(d:num) (l:CL_Level).
             CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               d
               (CL_Expr_const CL_quotMkName [l]) =
               SOME (CL_Term_Term_const CL_Term_BConst_quotMk [CL_Level_eval psi l]))))
Proof
  rpt strip_tac >>
  ‘!phi. m CL_quotMkName phi = CL_Term_Term_const CL_Term_BConst_quotMk [phi x]’ by
    metis_tac [CL_Model_quotMkLeafVal] >>
  ‘CL_quotMkName <> CL_ConstantInfo_name c0’ by metis_tac [] >>
  fs [Once CL_Verify_denote_def, CL_Env_findQ_def, FIND_thm,
        basis_quot_lps, CL_Verify_acvalWith_def, CL_Model_substFn_one]
QED

(* Lean: ConLeche.Model.quotRelTy  Model_BasisQuot.lean:120 *)
Definition CL_Model_quotRelTy_def:
  (CL_Model_quotRelTy : CL_Term_Term) =
    CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_sort 0))
End

(* Lean: ConLeche.Model.denote_quotA_type  Model_BasisQuot.lean:125 *)
Theorem CL_Model_denote_quotA_type:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
    CL_Verify_denote acval <| consts := (CL_quotA :: env.consts) ; tables := env.tables |> psi 0
      (CL_ConstantInfo_toConstantVal CL_quotA).type =
      SOME
        (CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
           (CL_Term_Term_pi CL_Model_quotRelTy (CL_Term_Term_sort (psi CL_uN))))
Proof
  simp [CL_quotA_def, CL_ConstantInfo_toConstantVal_def, CL_quotRel_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_prop_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_fvar,
        CL_Expr_instantiate1_def, CL_Level_eval_def, CL_Model_quotRelTy_def]
QED

(* Lean: ConLeche.Model.quotRelTy_eq  Model_BasisQuot.lean:135 *)
Theorem CL_Model_quotRelTy_eq:
  CL_Model_quotRelTy = CL_Semantics_relAV (CL_Term_Term_bvar 0)
Proof
  simp [CL_Model_quotRelTy_def, CL_Semantics_relAV_def,
        CL_Term_Term_lift_def, CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Model.quotA_reading_eq  Model_BasisQuot.lean:138 *)
Theorem CL_Model_quotA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_pi CL_Model_quotRelTy (CL_Term_Term_sort (psi CL_uN))) =
      CL_Semantics_BConst_typeAV CL_Term_BConst_quot [psi CL_uN]
Proof
  simp [CL_Model_quotRelTy_eq, CL_Semantics_BConst_typeAV_def,
        CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.quotMkTy  Model_BasisQuot.lean:143 *)
Definition CL_Model_quotMkTy_def:
  (CL_Model_quotMkTy : num -> CL_Term_Term) (u:num) =
    CL_Term_Term_pi (CL_Term_Term_sort u)
      (CL_Term_Term_pi CL_Model_quotRelTy
         (CL_Term_Term_pi (CL_Term_Term_bvar 1)
            (CL_Term_Term_app
               (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_quot [u]) (CL_Term_Term_bvar 2))
               (CL_Term_Term_bvar 1))))
End

Theorem basis_quotMk_type_expr[local]:
  (CL_ConstantInfo_toConstantVal CL_quotMkA).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
      (CL_Expr_forallE CL_quotRel
        (CL_Expr_forallE (CL_Expr_bvar 1)
          (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param CL_uN])
            (CL_Expr_bvar 2)) (CL_Expr_bvar 1)))) /\
  (!x. (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param x))
      (CL_Expr_forallE CL_quotRel
        (CL_Expr_forallE (CL_Expr_bvar 1)
          (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param x])
            (CL_Expr_bvar 2)) (CL_Expr_bvar 1)))))
Proof
  simp [CL_quotMkA_def, CL_ConstantInfo_toConstantVal_def, CL_quotRel_def,
        CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_prop_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_cnst_def,
        CL_Expr_instantiateLevelParams_def, CL_Level_subst_def, CL_Level_subst_go_def]
QED

Theorem basis_quotMk_read[local]:
  (!d. CL_Verify_denote acval env psi d (CL_Expr_const CL_quotName [CL_Level_param x]) =
       SOME (CL_Term_Term_const CL_Term_BConst_quot [psi x])) ==>
  CL_Verify_denote acval env psi 0
    (CL_Expr_forallE (CL_Expr_sort (CL_Level_param x))
      (CL_Expr_forallE CL_quotRel
        (CL_Expr_forallE (CL_Expr_bvar 1)
          (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param x])
            (CL_Expr_bvar 2)) (CL_Expr_bvar 1))))) = SOME (CL_Model_quotMkTy (psi x))
Proof
  strip_tac >>
  simp [CL_quotRel_def, CL_BasisDSL_piA_def, CL_BasisDSL_bv_def, CL_BasisDSL_prop_def,
        CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_fvar,
        CL_Verify_denote_app, CL_Expr_instantiate1_def, CL_Level_eval_def,
        CL_Model_quotMkTy_def, CL_Model_quotRelTy_def]
QED

(* Lean: ConLeche.Model.denote_quotMkTy  Model_BasisQuot.lean:150 *)
Theorem CL_Model_denote_quotMkTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_quotName) ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
            <| consts := (c0 :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_quotMkA).type =
            SOME (CL_Model_quotMkTy (psi CL_uN))))
Proof
  rpt strip_tac >> simp [basis_quotMk_type_expr] >>
  irule basis_quotMk_read >> gen_tac >>
  qpat_x_assum ‘CL_SetTheory _’ (fn h =>
    qpat_x_assum ‘CL_Model_EnvModel _ _ _’ (fn hm =>
      qpat_x_assum ‘CL_ConstantInfo_name _ <> CL_quotName’ (fn hne =>
        qpat_x_assum ‘CL_Env_findQ _ CL_quotName = SOME _’ (fn hq =>
          let
            val th = MATCH_MP CL_Model_denote_quotLeaf h
            val th = MP (Q.SPECL [‘env’, ‘m’] th) hm
            val th = MP (MP (Q.SPECL [‘A’, ‘q’, ‘c0’, ‘psi’] th) hne) hq
          in
            mp_tac (Q.SPECL [‘d’, ‘CL_Level_param CL_uN’] th)
          end)))) >>
  simp [CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.denote_quotMkTyAt  Model_BasisQuot.lean:172 *)
Theorem CL_Model_denote_quotMkTyAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (x:CL_Name) (c0:CL_ConstantInfo) (psi:CL_Name -> num).
          ~(CL_ConstantInfo_name c0 = CL_quotName) ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
            <| consts := (c0 :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type =
            SOME (CL_Model_quotMkTy (psi x))))
Proof
  rpt strip_tac >> simp [basis_quotMk_type_expr] >>
  irule basis_quotMk_read >> gen_tac >>
  qpat_x_assum ‘CL_SetTheory _’ (fn h =>
    qpat_x_assum ‘CL_Model_EnvModel _ _ _’ (fn hm =>
      qpat_x_assum ‘CL_ConstantInfo_name _ <> CL_quotName’ (fn hne =>
        qpat_x_assum ‘CL_Env_findQ _ CL_quotName = SOME _’ (fn hq =>
          let
            val th = MATCH_MP CL_Model_denote_quotLeaf h
            val th = MP (Q.SPECL [‘env’, ‘m’] th) hm
            val th = MP (MP (Q.SPECL [‘A’, ‘q’, ‘c0’, ‘psi’] th) hne) hq
          in
            mp_tac (Q.SPECL [‘d’, ‘CL_Level_param x’] th)
          end)))) >>
  simp [CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.denote_quotMkA_type  Model_BasisQuot.lean:193 *)
Theorem CL_Model_denote_quotMkA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (psi:CL_Name -> num).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotMkA) A)
            <| consts := (CL_quotMkA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_quotMkA).type =
            SOME (CL_Model_quotMkTy (psi CL_uN))))
Proof
  rpt strip_tac >>
  ‘CL_ConstantInfo_name CL_quotMkA = CL_quotMkName’ by
    simp [CL_ConstantInfo_name_def, CL_quotMkA_def, CL_ConstantInfo_toConstantVal_def] >>
  qpat_x_assum ‘CL_SetTheory _’ (mp_tac o MATCH_MP CL_Model_denote_quotMkTy) >>
  disch_then (qspecl_then [‘env’, ‘m’] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘A’, ‘q’, ‘CL_quotMkA’, ‘psi’] mp_tac) >>
  simp [basis_quot_names]
QED

(* Lean: ConLeche.Model.quotMkA_reading_eq  Model_BasisQuot.lean:200 *)
Theorem CL_Model_quotMkA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Model_quotMkTy (psi CL_uN) = CL_Semantics_BConst_typeAV CL_Term_BConst_quotMk [psi CL_uN]
Proof
  simp [CL_Model_quotMkTy_def, CL_Model_quotRelTy_eq, CL_Semantics_BConst_typeAV_def,
        CL_Semantics_quotAV_def, CL_Term_Term_mkAppN_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem basis_quot_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  REWRITE_TAC [ONE, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.relAV_interp  Model_BasisQuot.lean:204 *)
Theorem CL_Model_relAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aset:'V).
       CL_Semantics_interp L (CL_Semantics_cons Aset rho) (CL_Semantics_relAV (CL_Term_Term_bvar 0)) =
         CL_SetModel_relSpace L Aset)
Proof
  rpt strip_tac >>
  once_rewrite_tac [GSYM CL_Model_quotRelTy_eq] >>
  simp [CL_Model_quotRelTy_def, CL_SetModel_relSpace_def,
        CL_Semantics_interp_pi, CL_Semantics_interp_bvar, CL_Semantics_interp_sort,
        CL_Semantics_cons_def, basis_quot_cons_one]
QED

(* Lean: ConLeche.Model.quotRelTy_interp  Model_BasisQuot.lean:209 *)
Theorem CL_Model_quotRelTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aset:'V).
       CL_Semantics_interp L (CL_Semantics_cons Aset rho) CL_Model_quotRelTy = CL_SetModel_relSpace L Aset)
Proof
  simp [CL_Model_quotRelTy_eq, CL_Model_relAV_interp]
QED
