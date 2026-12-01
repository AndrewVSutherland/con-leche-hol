Theory CL3_Model_AxiomMem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_EnvPreds CLT_Model_Env_EnvModel CLT_SetModel_Value CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetModel_Ops_3 CL_Semantics_Interp_1
  CL_SetModel_Ops_1 CL_SetTheory_Derive_Pt_2 CLT_Kernel_Basis_Builder CL_SetTheory_Basic_1 CL3_Kernel_StdAxioms_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Basic_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.app_mem_pi  Model_AxiomMem.lean:45 *)
Theorem CL_Model_app_mem_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (Ba:CL_Term_Term) (f:'V) (a:'V).
       L.Mem f (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba)) ==>
       L.Mem a (CL_Semantics_interp L rho Aa) ==>
       L.Mem (CL_SetTheory_app L f a) (CL_Semantics_interp L (CL_Semantics_cons a rho) Ba))
Proof
  rw [CL_Semantics_interp_pi] >>
  qspecl_then [`L`, `CL_Semantics_interp L rho Aa`, `f`, `a`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba`] mp_tac
    CL_SetModel_app_mem_piV >> simp []
QED

(* Lean: ConLeche.Model.pt_mem_piV_of  Model_AxiomMem.lean:53 *)
Theorem CL_Model_pt_mem_piV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L) /\ L.Mem (CL_SetTheory_pt L) (B x)) ==>
       L.Mem (CL_SetTheory_pt L) (CL_SetModel_piV L A B))
Proof
  rpt strip_tac >>
  `!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)` by metis_tac [] >>
  simp [CL_SetModel_piV_def, CL_SetModel_propN_def, CL_SetModel_piR_def,
        CL_SetTheory_mem_truthVal] >> metis_tac []
QED

(* Lean: ConLeche.Model.piV_mem_univZero_of  Model_AxiomMem.lean:61 *)
Theorem CL_Model_piV_mem_univZero_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)) ==>
       L.Mem (CL_SetModel_piV L A B) (CL_SetTheory_univZero L))
Proof
  rw [CL_SetModel_piV_def, CL_SetModel_propN_def,
      CL_SetModel_piR_zero_mem_univZero]
QED

(* Lean: ConLeche.Model.iffRec_shapeS  Model_AxiomMem.lean:72 *)
Theorem CL_Model_iffRec_shapeS:
  !(ty:CL_Expr).
    ty = (CL_ConstantInfo_toConstantVal CL_iffRecA).type ==>
    ty =
      CL_Expr_forallE (CL_Expr_sort CL_Level_zero)
        (CL_Expr_forallE (CL_Expr_sort CL_Level_zero)
           (CL_Expr_forallE
              (CL_Expr_forallE
                 (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_iffName []) (CL_Expr_bvar 1)) (CL_Expr_bvar 0))
                 (CL_Expr_sort (CL_Level_param CL_uN)))
              (CL_Expr_forallE
                 (CL_Expr_forallE (CL_Expr_forallE (CL_Expr_bvar 2) (CL_Expr_bvar 2))
                    (CL_Expr_forallE (CL_Expr_forallE (CL_Expr_bvar 2) (CL_Expr_bvar 4))
                       (CL_Expr_app (CL_Expr_bvar 2)
                          (CL_Expr_app
                             (CL_Expr_app
                                (CL_Expr_app
                                   (CL_Expr_app (CL_Expr_const CL_iffIntroName []) (CL_Expr_bvar 4))
                                   (CL_Expr_bvar 3))
                                (CL_Expr_bvar 1))
                             (CL_Expr_bvar 0)))))
                 (CL_Expr_forallE
                    (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_iffName []) (CL_Expr_bvar 3))
                       (CL_Expr_bvar 2))
                    (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0))))))
Proof
  simp [CL_iffRecA_def, CL_ConstantInfo_toConstantVal_def, CL_iffRecIntro_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_piA_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_u_def, CL_BasisDSL_uN_def,
        CL_BasisDSL_bn_def, CL_uN_def, CL_BasisDSL_ap2_def,
        CL_BasisDSL_ap4_def, CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def]
QED

(* Lean: ConLeche.Model.eq_of_impls  Model_AxiomMem.lean:101 *)
Theorem CL_Model_eq_of_impls:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V) (f:'V) (g:'V).
       L.Mem A (CL_SetTheory_univ L 0) ==>
       L.Mem B (CL_SetTheory_univ L 0) ==>
       L.Mem f (CL_SetModel_piV L A (\(x:'V). B)) ==>
       L.Mem g (CL_SetModel_piV L B (\(x:'V). A)) ==>
       A = B)
Proof
  rpt strip_tac >>
  `(L.Mem (CL_SetTheory_pt L) A ==> L.Mem (CL_SetTheory_pt L) B)` by
    (strip_tac >>
     `L.Mem (CL_SetTheory_app L f (CL_SetTheory_pt L)) B` by
       (qspecl_then [`L`, `A`, `f`, `CL_SetTheory_pt L`, `\x. B`] mp_tac
          CL_SetModel_app_mem_piV >> simp []) >>
     metis_tac [CL_SetTheory_mem_univ_zero]) >>
  `(L.Mem (CL_SetTheory_pt L) B ==> L.Mem (CL_SetTheory_pt L) A)` by
    (strip_tac >>
     `L.Mem (CL_SetTheory_app L g (CL_SetTheory_pt L)) A` by
       (qspecl_then [`L`, `B`, `g`, `CL_SetTheory_pt L`, `\x. A`] mp_tac
          CL_SetModel_app_mem_piV >> simp []) >>
     metis_tac [CL_SetTheory_mem_univ_zero]) >>
  qpat_assum `CL_SetTheory L` (irule o CONJUNCT1 o REWRITE_RULE [CL_SetTheory_def]) >>
  metis_tac [CL_SetTheory_mem_univ_zero]
QED
