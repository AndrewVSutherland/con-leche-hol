Theory CL3_Model_BasisQuot_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CLT_Kernel_Expr CLT_Kernel_Level CLT_Verify_EnvPreds CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_SetTheory_Derive_Pt CLT_Verify_Level
  CL3_Verify_Denote_Pinned_1 CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19
  CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.quotLift_eqLaws  Model_BasisQuot.lean:2435 *)
Theorem CL_Model_quotLift_eqLaws:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Verify_EqStored env ==>
       (!(psi:CL_Name -> num).
          (!(rho:num -> 'V) (TT:'V) (x:'V) (y:'V).
             L.Mem TT (CL_SetTheory_univ L (psi CL_vN)) ==>
             L.Mem x TT ==>
             L.Mem y TT ==>
             CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_Semantics_interp L rho
                        (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN])))
                     TT)
                  x)
               y =
               CL_SetTheory_eqv L x y) /\
          (!(rho:num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
             CL_Semantics_WellDenoted L rho Aa ==>
             CL_Semantics_WellDenoted L rho la ==>
             CL_Semantics_WellDenoted L rho ra ==>
             L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L (psi CL_vN)) ==>
             L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho Aa) ==>
             L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho Aa) ==>
             CL_Semantics_WellDenoted L rho
               (CL_Term_Term_app
                  (CL_Term_Term_app
                     (CL_Term_Term_app
                        (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
                        Aa)
                     la)
                  ra) /\
             L.Mem
               (CL_Semantics_interp L rho
                  (CL_Term_Term_app
                     (CL_Term_Term_app
                        (CL_Term_Term_app
                           (FST mp CL_eqName
                              (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
                           Aa)
                        la)
                     ra))
               (CL_SetTheory_univZero L))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  `CL_Model_EqLaw L env (FST mp)` by fs [CL_Model_EnvModelM_def] >>
  qpat_x_assum `CL_SetTheory L` (fn hL =>
    qspecl_then [`env`, `FST mp`] mp_tac (MATCH_MP CL_Model_EqLaw_at hL)) >>
  simp [] >>
  disch_then (qspec_then `CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]` mp_tac) >>
  simp [CL_Level_substFn_def, CL_Level_eval_def]
QED
