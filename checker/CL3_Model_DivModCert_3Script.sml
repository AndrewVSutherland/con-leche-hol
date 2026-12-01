Theory CL3_Model_DivModCert_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Semantics_Interp_1 CL_Verify_Denote_1
  CL_Semantics_WellDenoted_1 CL_Kernel_Expr_2 CL_Kernel_Name_1 CL3_Semantics_DivModEval_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1
  CL3_Model_DivModCert_1 CL3_Model_DivModCert_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dmNatFrag  Model_DivModCert.lean:254 *)
Definition CL_Model_dmNatFrag_def:
  ((CL_Model_dmNatFrag : CL_Name list -> CL_Name list -> CL_Expr -> bool) (bins:CL_Name list)
     (uns:CL_Name list)
     (CL_Expr_app (CL_Expr_app (CL_Expr_const n us) a) b) <=>
     ((MEM n bins /\ NULL us) /\ CL_Model_dmNatFrag bins uns a) /\ CL_Model_dmNatFrag bins uns b) /\
  ((CL_Model_dmNatFrag : CL_Name list -> CL_Name list -> CL_Expr -> bool) (bins:CL_Name list)
     (uns:CL_Name list)
     (CL_Expr_app (CL_Expr_const n us) a) <=>
     (MEM n uns /\ NULL us) /\ CL_Model_dmNatFrag bins uns a) /\
  ((CL_Model_dmNatFrag : CL_Name list -> CL_Name list -> CL_Expr -> bool) (bins:CL_Name list)
     (uns:CL_Name list)
     (CL_Expr_const n us) <=>
     n = CL_natZeroName /\ NULL us) /\
  ((CL_Model_dmNatFrag : CL_Name list -> CL_Name list -> CL_Expr -> bool) (bins:CL_Name list)
     (uns:CL_Name list)
     (CL_Expr_fvar i ty) <=>
     (i = 0 \/ i = 1) /\ ty = CL_Expr_const CL_natName []) /\
  ((CL_Model_dmNatFrag : CL_Name list -> CL_Name list -> CL_Expr -> bool) (bins:CL_Name list)
     (uns:CL_Name list)
     _ <=>
     F)
End

Theorem dmNatFrag_read_app:
  CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' f) = SOME fa /\
  CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' a) = SOME aa ==>
  CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' (CL_Expr_app f a)) =
    SOME (CL_Term_Term_app fa aa)
Proof
  strip_tac >> PURE_REWRITE_TAC [CL_Expr_substConst0_def, CL_Verify_denote_app] >>
  simp []
QED

(* Lean: ConLeche.Model.dmNatFrag_graded  Model_DivModCert.lean:267 *)
Theorem CL_Model_dmNatFrag_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (bins:CL_Name list) (uns:CL_Name list) (d:num) (natS:'V).
          (!(n:CL_Name).
             MEM n (CL_natZeroName :: (bins ++ uns)) ==>
             (!(d':num).
                CL_Verify_denote m env psi d' (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
                  SOME (CL_Verify_acvalWith m c A n psi))) ==>
          (!(n:CL_Name) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Verify_acvalWith m c A n psi)) ==>
          (!(n:CL_Name).
             MEM n bins ==>
             (!(rho:num -> 'V).
                CL_Model_DmBinV L natS natS (CL_Semantics_interp L rho (CL_Verify_acvalWith m c A n psi)))) ==>
          (!(n:CL_Name).
             MEM n uns ==>
             (!(rho:num -> 'V).
                CL_Model_DmUnV L natS natS (CL_Semantics_interp L rho (CL_Verify_acvalWith m c A n psi)))) ==>
          (!(rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho (CL_Verify_acvalWith m c A CL_natZeroName psi)) natS) ==>
          (!(e:CL_Expr).
             CL_Model_dmNatFrag bins uns e ==>
             (?(ea:CL_Term_Term).
                CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' e) = SOME ea /\
                (!(rho:num -> 'V).
                   L.Mem (rho (d - 1 - 0)) natS ==>
                   L.Mem (rho (d - 1 - 1)) natS ==>
                   CL_Semantics_WellDenoted L rho ea /\
                   L.Mem (CL_Semantics_interp L rho ea) natS /\
                   CL_Semantics_interp L rho ea =
                     CL_Semantics_dmEvalV L
                       (\(n:CL_Name). CL_Semantics_interp L rho (CL_Verify_acvalWith m c A n psi))
                       (rho (d - 1 - 0))
                       (rho (d - 1 - 1))
                       e)))))
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >>
  ntac 8 gen_tac >> ntac 5 disch_tac >>
  measureInduct_on ‘CL_Expr_size e’ >>
  Cases_on ‘e’ >> simp [CL_Model_dmNatFrag_def, NULL_EQ] >>
  TRY (rename1 ‘CL_Model_dmNatFrag bins uns (CL_Expr_app f b)’ >>
       Cases_on ‘f’ >> simp [CL_Model_dmNatFrag_def, NULL_EQ] >>
       TRY (rename1 ‘CL_Model_dmNatFrag bins uns (CL_Expr_app (CL_Expr_app h a) b)’ >>
            Cases_on ‘h’ >> simp [CL_Model_dmNatFrag_def, NULL_EQ])) >>
  rpt strip_tac >> gvs []
  >~ [‘CL_Semantics_dmEvalV _ _ _ _ (CL_Expr_fvar 0 _)’] >-
    (qexists_tac ‘CL_Term_Term_bvar (d - 1)’ >>
     simp [CL_Expr_substConst0_def, CL_Verify_denote_fvar, CL_Semantics_dmEvalV_def,
           CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar])
  >~ [‘CL_Semantics_dmEvalV _ _ _ _ (CL_Expr_fvar 1 _)’] >-
    (qexists_tac ‘CL_Term_Term_bvar (d - 1 - 1)’ >>
     simp [CL_Expr_substConst0_def, CL_Verify_denote_fvar, CL_Semantics_dmEvalV_def,
           CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar])
  >~ [‘CL_Semantics_dmEvalV _ _ _ _ (CL_Expr_const CL_natZeroName [])’] >-
    simp [CL_Semantics_dmEvalV_def]
  >~ [‘CL_Semantics_dmEvalV _ _ _ _ (CL_Expr_app (CL_Expr_const n []) a)’] >-
    (‘CL_Expr_size a < CL_Expr_size (CL_Expr_app (CL_Expr_const n []) a)’ by
       (simp [CL_Expr_size_def] >> decide_tac) >>
     qpat_x_assum ‘!z. CL_Expr_size z < _ ==> _’ (qspec_then ‘a’ mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- simp [] >>
     disch_then (qx_choose_then ‘aa’ strip_assume_tac) >>
     ‘CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
      SOME (CL_Verify_acvalWith m c A n psi)’ by (first_x_assum irule >> simp [MEM_APPEND]) >>
     qexists_tac ‘CL_Term_Term_app (CL_Verify_acvalWith m c A n psi) aa’ >>
     conj_tac >- (irule dmNatFrag_read_app >> simp []) >>
     rpt gen_tac >> rpt disch_tac >>
     qpat_x_assum ‘!rho. _ ==> _ ==> CL_Semantics_WellDenoted L rho aa /\ _’
       (qspec_then ‘rho’ mp_tac) >> impl_tac >- simp [] >> impl_tac >- simp [] >>
     simp [] >> strip_tac >>
     simp [CL_Semantics_interp_app, CL_Semantics_dmEvalV_def] >>
     metis_tac [CL_Model_DmUnV_ok1, CL_Model_DmUnV_app])
  >> rename1 ‘CL_Semantics_dmEvalV _ _ _ _ (CL_Expr_app (CL_Expr_app (CL_Expr_const n []) a) b)’ >>
  ‘CL_Expr_size a < CL_Expr_size (CL_Expr_app (CL_Expr_app (CL_Expr_const n []) a) b) /\
   CL_Expr_size b < CL_Expr_size (CL_Expr_app (CL_Expr_app (CL_Expr_const n []) a) b)’ by
     (simp [CL_Expr_size_def] >> decide_tac) >>
  qpat_assum ‘!z. CL_Expr_size z < _ ==> _’ (qspec_then ‘a’ mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qx_choose_then ‘aa’ strip_assume_tac) >>
  qpat_x_assum ‘!z. CL_Expr_size z < _ ==> _’ (qspec_then ‘b’ mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qx_choose_then ‘ba’ strip_assume_tac) >>
  ‘CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
   SOME (CL_Verify_acvalWith m c A n psi)’ by (first_x_assum irule >> simp [MEM_APPEND]) >>
  qexists_tac ‘CL_Term_Term_app (CL_Term_Term_app (CL_Verify_acvalWith m c A n psi) aa) ba’ >>
  conj_tac >- (irule dmNatFrag_read_app >> simp [] >> irule dmNatFrag_read_app >> simp []) >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum ‘!rho. _ ==> _ ==> CL_Semantics_WellDenoted L rho aa /\ _’
    (qspec_then ‘rho’ mp_tac) >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  simp [] >> strip_tac >>
  qpat_x_assum ‘!rho. _ ==> _ ==> CL_Semantics_WellDenoted L rho ba /\ _’
    (qspec_then ‘rho’ mp_tac) >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  simp [] >> strip_tac >>
  simp [CL_Semantics_interp_app, CL_Semantics_dmEvalV_def] >>
  metis_tac [CL_Model_DmBinV_wellDenoted, CL_Model_DmBinV_app]
QED
