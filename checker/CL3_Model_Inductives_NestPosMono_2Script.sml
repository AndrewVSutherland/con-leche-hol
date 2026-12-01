Theory CL3_Model_Inductives_NestPosMono_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_VClosed CL_Verify_Denote_Lemmas_1 CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Denote_Shift_2 CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Level CL_Verify_Shift_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_NoBVar_1 CL3_Model_Inductives_NestPosMono_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nest_body_noBVar:
  !d names lo hi ty body ba.
    hi <= d /\ CL_Expr_fvarsBelow d body /\
    ~CL_Expr_nestOcc names lo hi body /\
    (CL_Expr_fvarsBelow (d + 1)
       (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) ==>
     hi <= d + 1 ==>
     ~CL_Expr_nestOcc names lo hi
       (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) ==>
     CL_Semantics_NoBVar (CL_Model_holeP (d + 1) lo hi) ba) ==>
    CL_Semantics_NoBVar (CL_Semantics_shiftP (CL_Model_holeP d lo hi)) ba
Proof
  rpt strip_tac >>
  `~(lo <= d /\ d < hi)` by decide_tac >>
  `CL_Expr_fvarsBelow (d + 1)
      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (irule CL_Expr_fvarsBelow_instantiate1 >> asm_rewrite_tac []) >>
  `hi <= d + 1` by decide_tac >>
  `~CL_Expr_nestOcc names lo hi
      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (mp_tac (Q.SPECL [`names`, `lo`, `hi`, `d`] CL_Model_nestOcc_instantiate1_fvar) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`ty`, `body`, `0`] mp_tac) >>
     asm_rewrite_tac []) >>
  `CL_Semantics_NoBVar (CL_Model_holeP (d + 1) lo hi) ba` by
    (qpat_x_assum `CL_Expr_fvarsBelow _ _ ==> _` mp_tac >> asm_rewrite_tac []) >>
  irule CL_Semantics_NoBVar_mono >>
  qexists_tac `CL_Model_holeP (d + 1) lo hi` >>
  asm_simp_tac (srw_ss()) [CL_Model_holeP_succ]
QED

Theorem nest_lit_noBVar:
  !m env phi d l ea P.
    (!n psi. CL_Term_Term_Closed (m n psi)) /\
    CL_Verify_denote m env phi d (CL_Expr_lit l) = SOME ea ==>
    CL_Semantics_NoBVar P ea
Proof
  rpt strip_tac >> irule CL_Model_noBVar_of_closed >>
  `CL_Verify_denote m env phi 0 (CL_Expr_lit l) = SOME ea` by
    (Cases_on `l` >> fs [CL_Verify_denote_def]) >>
  irule CL_Verify_denote_bvarsBelow >>
  metis_tac [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.denote_noBVar_of_nestOcc'  Model_Inductives_NestPosMono.lean:102 *)
Theorem CL_Model_denote_noBVar_of_nestOcc':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (lo:num) (hi:num) (d:num) (e:CL_Expr) (ea:CL_Term_Term).
          CL_Expr_fvarsBelow d e ==>
          hi <= d ==>
          ~CL_Expr_nestOcc names lo hi e ==>
          CL_Verify_denote m env phi d e = SOME ea ==>
          CL_Semantics_NoBVar (CL_Model_holeP d lo hi) ea))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  qsuff_tac `!m env phi d e.
    (!n psi. CL_Term_Term_Closed (m n psi)) ==>
    !ea. CL_Expr_fvarsBelow d e ==> hi <= d ==>
    ~CL_Expr_nestOcc names lo hi e ==>
    CL_Verify_denote m env phi d e = SOME ea ==>
    CL_Semantics_NoBVar (CL_Model_holeP d lo hi) ea`
  >- metis_tac [CL_Model_EnvModel_def] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >>
  (TRY (rpt gen_tac >> rpt strip_tac >>
        qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_lit _) = SOME _` assume_tac >>
        metis_tac [nest_lit_noBVar] >> NO_TAC)) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_nestOcc_def,
        Once CL_Verify_denote_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs [CL_Semantics_NoBVar_def] >>
  TRY (gvs [CL_Model_holeP_def] >> decide_tac >> NO_TAC) >>
  metis_tac [nest_body_noBVar, CL_Model_noBVar_of_closed,
             CL_Term_Term_Closed_def, CL_Model_noBVar_projNV]
QED
