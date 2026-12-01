Theory CL3_Model_AxiomMem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CL_Verify_EnvWF_1 CLT_Kernel_Env CLT3_Kernel_StdAxioms CLT_Term_Syntax CL_SetModel_Ops_3
  CLT_Kernel_Level CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CL_SetTheory_Derive_Univ_1
  CLT_SetModel_Ops CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvPreds CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CL3_SetTheory_Basic_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_SetTheory_Derive_Pt_1 CL3_Model_AxiomMem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem axiommem_const_type[local]:
  CL_Model_EnvModelM L env m data /\
  CL_Env_findQ env n = SOME ci /\
  CL_Verify_denote m env phi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ty ==>
  L.Mem (CL_Semantics_interp L rho (m n phi)) (CL_Semantics_interp L rho ty)
Proof
  simp [CL_Model_EnvModelM_def] >>
  metis_tac [CL_Env_findQ_mem, CL_Env_findQ_name]
QED

Theorem axiommem_no_level_params[local]:
  CL_Model_EnvModel L env m /\ CL_Env_findQ env n = SOME ci /\
  (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==> m n phi = m n psi
Proof
  simp [CL_Model_EnvModel_def] >> metis_tac [MEM]
QED

Theorem axiommem_cons_indices[local]:
  !x r. CL_Semantics_cons x r 1 = r 0 /\ CL_Semantics_cons x r 2 = r 1 /\
        CL_Semantics_cons x r 3 = r 2 /\ CL_Semantics_cons x r 4 = r 3
Proof
  EVAL_TAC >> simp []
QED

(* Lean: ConLeche.Model.iff_forces_eq  Model_AxiomMem.lean:112 *)
Theorem CL_Model_iff_forces_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvI:CL_ConstantVal) (caps:CL_IndCaps) (cvIi:CL_ConstantVal) (cvIr:CL_ConstantVal) (Ti:CL_Name) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env CL_iffName = SOME (CL_ConstantInfo_indInfo cvI caps) ==>
          cvI.levelParams = [] ==>
          CL_Env_findQ env CL_iffIntroName = SOME (CL_ConstantInfo_ctorInfo cvIi 2 2 Ti) ==>
          cvIi.levelParams = [] ==>
          CL_Env_findQ env CL_iffRecName = SOME (CL_ConstantInfo_recInfo cvIr mI rP isK rules) ==>
          cvIr.type = (CL_ConstantInfo_toConstantVal CL_iffRecA).type ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (B:'V) (w:'V).
             L.Mem A (CL_SetTheory_univ L 0) ==>
             L.Mem B (CL_SetTheory_univ L 0) ==>
             L.Mem w
               (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_iffName psi)) A)
                  B) ==>
             A = B)))
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `FST mp CL_iffName (\n. 0) = FST mp CL_iffName psi` by
    metis_tac [axiommem_no_level_params, CL_ConstantInfo_toConstantVal_def] >>
  `!d. CL_Verify_denote (FST mp) env (\n. 0) d (CL_Expr_const CL_iffName []) =
       SOME (FST mp CL_iffName (\n. 0))` by
    (gen_tac >> irule CL_Model_denote_levelless_const >>
     qexists_tac `CL_ConstantInfo_indInfo cvI caps` >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `!d. CL_Verify_denote (FST mp) env (\n. 0) d (CL_Expr_const CL_iffIntroName []) =
       SOME (FST mp CL_iffIntroName (\n. 0))` by
    (gen_tac >> irule CL_Model_denote_levelless_const >>
     qexists_tac `CL_ConstantInfo_ctorInfo cvIi 2 2 Ti` >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  drule_then assume_tac CL_Model_iffRec_shapeS >>
  qpat_x_assum `cvIr.type = (CL_ConstantInfo_toConstantVal CL_iffRecA).type` kall_tac >>
    `CL_Verify_denote (FST mp) env (\n. 0) 0
       (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_recInfo cvIr mI rP isK rules)).type =
       SOME (CL_Term_Term_pi (CL_Term_Term_sort 0)
        (CL_Term_Term_pi (CL_Term_Term_sort 0)
          (CL_Term_Term_pi
            (CL_Term_Term_pi
              (CL_Term_Term_app (CL_Term_Term_app (FST mp CL_iffName (\n. 0))
                 (CL_Term_Term_bvar 1)) (CL_Term_Term_bvar 0)) (CL_Term_Term_sort 0))
            (CL_Term_Term_pi
              (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 2))
                (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 4))
                  (CL_Term_Term_app (CL_Term_Term_bvar 2)
                    (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app
                      (FST mp CL_iffIntroName (\n. 0)) (CL_Term_Term_bvar 4))
                      (CL_Term_Term_bvar 3)) (CL_Term_Term_bvar 1)) (CL_Term_Term_bvar 0)))))
              (CL_Term_Term_pi
                (CL_Term_Term_app (CL_Term_Term_app (FST mp CL_iffName (\n. 0))
                  (CL_Term_Term_bvar 3)) (CL_Term_Term_bvar 2))
                (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0)))))))` by
      (simp [CL_ConstantInfo_toConstantVal_def, CL_Verify_denote_forallE,
             CL_Verify_denote_sort, CL_Verify_denote_app, CL_Verify_denote_fvar,
             CL_Expr_instantiate1_def, CL_Level_eval_def]) >>
  `!r. CL_Semantics_interp L r (FST mp CL_iffName (\n. 0)) =
       CL_Semantics_interp L rho (FST mp CL_iffName psi)` by
     (gen_tac >> asm_rewrite_tac [] >> metis_tac [CL_Model_acval_interp_closed]) >>
  qpat_x_assum `FST mp CL_iffName (\n. 0) = FST mp CL_iffName psi` kall_tac >>
  drule_all axiommem_const_type >>
  disch_then (qspec_then `rho` mp_tac) >>
  simp [CL_Semantics_interp_pi, CL_Semantics_interp_sort, CL_Semantics_interp_app,
        CL_Semantics_interp_bvar, CL_Semantics_cons_def, axiommem_cons_indices] >>
  disch_then (fn h0 =>
    let
      fun use_h pat k = qpat_x_assum pat (fn th => assume_tac th >> k th)
      fun app rule hf ha = BETA_RULE (MATCH_MP (MATCH_MP rule hf) ha)
    in
      use_h `CL_SetTheory L` (fn hL =>
        let val app = app (MATCH_MP CL_SetModel_app_mem_piV hL) in
          use_h `L.Mem A (CL_SetTheory_univ L 0)` (fn hA =>
          use_h `L.Mem B (CL_SetTheory_univ L 0)` (fn hB =>
            assume_tac (app (app h0 hA) hB))) >>
          qabbrev_tac `D = CL_SetTheory_app L (CL_SetTheory_app L
            (CL_Semantics_interp L rho (FST mp CL_iffName psi)) A) B` >>
          qabbrev_tac `M = CL_SetModel_lamV L D (\x. CL_SetTheory_eqv L A B)` >>
          qabbrev_tac `P = CL_SetModel_piV L A (\x. B)` >>
          qabbrev_tac `Q = CL_SetModel_piV L B (\y. A)` >>
          qabbrev_tac `mn = CL_SetModel_lamV L P (\x.
            CL_SetModel_lamV L Q (\y. CL_SetTheory_pt L))` >>
          `L.Mem M (CL_SetModel_piV L D (\x. CL_SetTheory_univ L 0))` by
            (simp [Abbr `M`] >> irule CL_SetModel_lamV_mem >>
             simp [CL_SetTheory_eqv_mem_univ, CL_SetTheory_IsTy_univ]) >>
          `L.Mem mn (CL_SetModel_piV L P (\x. CL_SetModel_piV L Q (\y.
             CL_SetTheory_app L M
               (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L
                 (CL_SetTheory_app L
                   (CL_Semantics_interp L
                     (CL_Semantics_cons y (CL_Semantics_cons x
                       (CL_Semantics_cons M (CL_Semantics_cons B (CL_Semantics_cons A rho)))))
                     (FST mp CL_iffIntroName (\n. 0))) A) B) x) y))))` by
            (simp [Abbr `mn`] >> irule CL_SetModel_lamV_mem >>
             simp [CL_SetModel_IsTy_piV] >> rpt strip_tac >>
             irule CL_SetModel_lamV_mem >> simp [] >> rpt strip_tac >>
             fs [Abbr `P`, Abbr `Q`] >> metis_tac [CL_Model_eq_of_impls]) >>
          use_h `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L _ A) B) _` (fn h2 =>
          use_h `L.Mem M _` (fn hM => use_h `L.Mem mn _` (fn hmn =>
          use_h `L.Mem w D` (fn hw =>
             mp_tac (app (app (app h2 hM) hmn) hw) >>
             simp [Abbr `M`, CL_SetModel_app_lamV] >>
             metis_tac [CL_SetTheory_eq_of_mem_eqv]))))
        end)
    end)
QED
