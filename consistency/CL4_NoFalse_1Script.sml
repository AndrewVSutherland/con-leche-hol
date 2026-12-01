Theory CL4_NoFalse_1
Ancestors
  list
  CLT_Kernel_Env CLT_SetTheory_Core CLT3_IsModel CLT4_IsModelBasis
  CL4_IsModelBasis_1 CL3_Model_PureChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* A constant of type `False`: no model holds it (Lean: ConLeche/Semantics/NoFalse.lean), and its
   composition with the main theorem `CL_model_exists`.  The statements are pasted verbatim from
   trusted_t4/TOP_STATEMENTS.txt. *)

(* Lean: ConLeche.IsModel.no_False_constant  ConLeche/Semantics/NoFalse.lean:31-36 *)
Theorem CL_IsModel_no_False_constant:
!L.
  CL_SetTheory L ==>
  (!CC.
     (?model. CL_IsModel L model CC) ==>
     CL_DeclaresFalse CC ==>
     (!c. CC c ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
Proof
  rpt strip_tac >>
  `CL_HasConstant CC (CL_ConstantInfo_toConstantVal c).name (CL_ConstantInfo_toConstantVal c).levelParams
     (CL_Expr_const CL_falseName [])` by
    (simp [CL_HasConstant_def] >> qexists_tac `c` >> fs [CL_ConstantInfo_type_def] >>
     simp [CL_ConstantVal_component_equality]) >>
  metis_tac [CL_IsModel_no_false_record]
QED

(* COMPOSED: `CL_model_exists` (the main theorem, Lean ConLeche.model_exists) + the theorem above
   (Lean concludes ConLeche.json_no_False, ConLeche/Model/IsModelJson.lean:55-62, by this composition). *)
Theorem CL_no_False_of_declaresFalse:
!L.
  CL_SetTheory L ==>
  (!pins maxNatSize ds.
     CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
     CL_DeclaresFalse (\x. MEM x (CL_constantsOf ds)) ==>
     (!c. MEM c (CL_constantsOf ds) ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
Proof
  rpt strip_tac >>
  (* a model of the stream's constants: the main theorem *)
  qspec_then `L` mp_tac CL_model_exists >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`pins`, `maxNatSize`, `ds`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* no model of constants declaring `False` holds a constant of type `False` *)
  qspec_then `L` mp_tac CL_IsModel_no_False_constant >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `\x. MEM x (CL_constantsOf ds)` mp_tac) >>
  (impl_tac >- (qexists_tac `model` >> first_assum ACCEPT_TAC)) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `c` mp_tac) >>
  BETA_TAC >> asm_rewrite_tac []
QED
