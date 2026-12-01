Theory CL4_NoFalse_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_Cached_Justify CLT3_Cached_Decls
  CLT_Verify_EnvWF CLT3_IsModel CLT4_IsModelBasis CL_Verify_EnvWF_1 CL3_Verify_IsModelRecords_1
  CL3_Verify_IsModelRecords_3 CL4_Verify_IsModelRecords_4 CL4_Semantics_DeclWF_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Port of the model-free half of ConLeche/Semantics/NoFalse.lean.  The statement is the frozen one of
   trusted_t4/TOP_STATEMENTS.txt (== CL_checkDecls_declaresFalse_of_constant), pasted verbatim. *)

(* Lean: ConLeche.checkDecls_declaresFalse_of_constant  Semantics_NoFalse.lean:38 *)
Theorem CL_checkDecls_declaresFalse_of_constant:
!pins maxNatSize ds.
  CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
  (!c.
     MEM c (CL_constantsOf ds) ==>
     CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==>
     CL_DeclaresFalse (\x. MEM x (CL_constantsOf ds)))
Proof
  simp [CL_Except_isOk_eq, CL_Cached_checkDecls_def] >> rpt strip_tac >>
  rename1 `CL_Cached_checkDeclsWith _ _ _ _ _ = CL_Except_ok env` >>
  (* the constant is stored *)
  drule CL_Cached_checkDecls_recordsStored >>
  simp [CL_Cached_sideRecords_def, CL_RecordsStored_def] >>
  disch_then drule >> strip_tac >>
  (* the environment is well formed, so its type's `False` is stored *)
  drule CL_Semantics_checkDecls_envWF >> simp [CL_EnvWF_def] >> strip_tac >>
  `CL_ConstWF env ci` by metis_tac [CL_Env_findQ_mem] >>
  irule CL_Cached_checkDecls_declaresFalse >>
  fs [CL_ConstWF_def, CL_StoredAs_def, CL_ConstantInfo_type_def] >>
  gvs [CL_Expr_constsResolve_def] >> metis_tac []
QED
