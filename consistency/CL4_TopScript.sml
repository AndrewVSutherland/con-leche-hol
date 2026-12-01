Theory CL4_Top
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set
  pair CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty
  CLT_Kernel_Basis_Eq CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat
  CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash
  CLT_Kernel_PropRead CLT_Kernel_PropWhen CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Model_Rules_IORel CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetModel_Ops CLT_SetModel_Tower CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic
  CLT_SetTheory_Core CLT_SetTheory_Derive_Choice CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot
  CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Univ CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed
  CLT_Verify_EnvPreds CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves
  CLT_Verify_Level CLT_Verify_ProjTele CLT_Verify_Shift CLT3_Cached_CheckerC CLT3_Cached_CoreC
  CLT3_Cached_Decls CLT3_Cached_ExprNodes CLT3_Cached_ExprOpsC CLT3_Cached_IndBlock CLT3_Cached_IndPass
  CLT3_Cached_IndPositivity CLT3_Cached_IndRec CLT3_Cached_IndTail CLT3_Cached_IotaReadC CLT3_Cached_Justify
  CLT3_Cached_Needs CLT3_Cached_ParsedC CLT3_Cached_StateC CLT3_IsModel CLT3_Kernel_Basis
  CLT3_Kernel_Basis_And CLT3_Kernel_Basis_Empty CLT3_Kernel_Basis_Eq CLT3_Kernel_Basis_False
  CLT3_Kernel_Basis_Names CLT3_Kernel_Basis_Nat CLT3_Kernel_Basis_Quot CLT3_Kernel_Canon CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_DeclCheck CLT3_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockRec CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockTail
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_IotaEq CLT3_Kernel_Inductives_IotaRead CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_StructParts
  CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Install CLT3_Kernel_Level CLT3_Kernel_Name
  CLT3_Kernel_NatOpPinSet CLT3_Kernel_PropRead CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT3_Kernel_TrustPins CLT3_Prelude CLT4_IsModelBasis
  CL4_IsModelBasis_1 CL4_NoFalse_1 CL4_NoFalse_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Umbrella theory of T4: each theorem has EXACTLY the frozen statement of
   trusted_t4/TOP_STATEMENTS.txt (pasted verbatim) and is proved from the theorem of the same name; CL_no_False is the
   composition of CL_no_False_of_declaresFalse and CL_checkDecls_declaresFalse_of_constant. *)

Theorem CL_IsModel_false_empty:
!L.
  CL_SetTheory L ==>
  (!model R. CL_IsModel L model R ==> CL_DeclaresFalse R ==> model CL_falseName [] = CL_SetTheory_empty L)
Proof
  FIRST [ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_false_empty, MATCH_ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_false_empty]
QED

Theorem CL_IsModel_eq_eqv:
!L.
  CL_SetTheory L ==>
  (!model R.
     CL_IsModel L model R ==>
     CL_DeclaresEq R ==>
     (!k A a b.
        L.Mem A (CL_SetTheory_univ L k) ==>
        L.Mem a A ==>
        L.Mem b A ==>
        CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (model CL_eqName [k]) A) a) b =
          CL_SetTheory_eqv L a b))
Proof
  FIRST [ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_eq_eqv, MATCH_ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_eq_eqv]
QED

Theorem CL_IsModel_no_false_record:
!L.
  CL_SetTheory L ==>
  (!model R.
     CL_IsModel L model R ==>
     CL_DeclaresFalse R ==>
     (!t ps. CL_HasConstant R t ps (CL_Expr_const CL_falseName []) ==> F))
Proof
  FIRST [ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_no_false_record, MATCH_ACCEPT_TAC CL4_IsModelBasis_1Theory.CL_IsModel_no_false_record]
QED

Theorem CL_IsModel_no_False_constant:
!L.
  CL_SetTheory L ==>
  (!CC.
     (?model. CL_IsModel L model CC) ==>
     CL_DeclaresFalse CC ==>
     (!c. CC c ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
Proof
  FIRST [ACCEPT_TAC CL4_NoFalse_1Theory.CL_IsModel_no_False_constant, MATCH_ACCEPT_TAC CL4_NoFalse_1Theory.CL_IsModel_no_False_constant]
QED

Theorem CL_no_False_of_declaresFalse:
!L.
  CL_SetTheory L ==>
  (!pins maxNatSize ds.
     CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
     CL_DeclaresFalse (\x. MEM x (CL_constantsOf ds)) ==>
     (!c. MEM c (CL_constantsOf ds) ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
Proof
  FIRST [ACCEPT_TAC CL4_NoFalse_1Theory.CL_no_False_of_declaresFalse, MATCH_ACCEPT_TAC CL4_NoFalse_1Theory.CL_no_False_of_declaresFalse]
QED

Theorem CL_checkDecls_declaresFalse_of_constant:
!pins maxNatSize ds.
  CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
  (!c.
     MEM c (CL_constantsOf ds) ==>
     CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==>
     CL_DeclaresFalse (\x. MEM x (CL_constantsOf ds)))
Proof
  FIRST [ACCEPT_TAC CL4_NoFalse_2Theory.CL_checkDecls_declaresFalse_of_constant, MATCH_ACCEPT_TAC CL4_NoFalse_2Theory.CL_checkDecls_declaresFalse_of_constant]
QED

Theorem CL_no_False:
!L.
  CL_SetTheory L ==>
  (!pins maxNatSize ds.
     CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
     (!c. MEM c (CL_constantsOf ds) ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
Proof
  rpt strip_tac >>
  (* the stream holds a constant of type `False`, so it declares the prelude's `False` *)
  qspecl_then [`pins`, `maxNatSize`, `ds`] mp_tac CL4_NoFalse_2Theory.CL_checkDecls_declaresFalse_of_constant >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `c` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* and no accepted stream declaring it has such a constant *)
  qspec_then `L` mp_tac CL4_NoFalse_1Theory.CL_no_False_of_declaresFalse >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`pins`, `maxNatSize`, `ds`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `c` mp_tac) >>
  asm_rewrite_tac []
QED
