Theory CL3_Model_BasisStep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
  CL3_Model_RecRulesCons_5 CL3_Model_BasisCons_1 CL3_Verify_Extend_Sibs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The erased proof fields of Lean's coreCons. *)
Theorem basis_coreCons_model[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  CL_Model_ConsHead env c0 A /\
  (!p1 p2. (!p. MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==>
                    p1 p = p2 p) ==> A p1 = A p2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  PURE_REWRITE_TAC [CL_Model_EnvModel_def, CL_Model_ConsHead_def] >> strip_tac >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rw [CL_Verify_acvalWith_def] >> metis_tac [])
  >- (irule (Q.SPECL [`env`, `m`, `CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A`, `c0`]
        CL_Model_basisPinnedTT_consFresh) >>
      simp [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne])
  >- metis_tac [CL_Verify_ProjOkT_cons]
  >- (irule CL_RecCtorsStored_cons >> simp [])
  >- (mp_tac (Q.SPECL [`m`, `env`, `c0`, `A`] CL_Verify_acvalWith_params) >>
      ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> simp [])
  >- (irule CL_Model_acvalWith_wellDenoted >> simp [])
QED

fun basis_prefix th xs = Q.SPECL xs (UNDISCH (Q.SPEC `L` th));

fun basis_cons th =
  Q.SPECL [`c0`, `A`] (UNDISCH (basis_prefix th [`env`, `mp`]));

(* Fix the new valuation before applying a row lemma. *)
val basis_mp_fst = ``FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)``;

fun basis_row n th =
  irule (DISCH_ALL (Q.SPEC
    `CL_Verify_acvalWith (^basis_mp_fst) (CL_ConstantInfo_name c0) A`
    (funpow n UNDISCH th)));

fun basis_scalar_row th =
  Q.SPECL [`c0`, `A`] (UNDISCH (UNDISCH
    (basis_prefix th [`env`, `^basis_mp_fst`])));


fun basis_goal name tac (g as (_,w)) =
  if can (find_term (fn t => is_const t andalso #Name (dest_thy_const t) = name)) w
  then tac g else NO_TAC g;

fun basis_step_tac rec_tac eq_tac =
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_EnvModelM L env (FST mp) (SND mp)` by fs [] >>
  `CL_Model_EnvModel L env (FST mp)` by fs [] >>
  `CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
     (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)` by
    (irule basis_coreCons_model >> simp []) >>
  qpat_assum `CL_Model_EnvModelM L env (FST mp) (SND mp)`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  drule CL_not_mem_natOpNames_of >> strip_tac >>
  irule (PURE_REWRITE_RULE [CL_Model_coreCons_def]
    (DISCH_ALL (basis_cons CL_Model_declStep_preserves_of_cons))) >>
  rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    basis_goal "CL_Model_LeafReads" (metis_tac []),
    basis_goal "CL_Model_NatHeads"
      (gen_tac >> basis_row 3 (basis_cons CL_Model_natHeads_cons_offNat) >> simp []),
    basis_goal "CL_Model_NatOps"
      (gen_tac >> basis_row 2 (Q.SPECL [`c0`, `A`]
        (UNDISCH (Q.SPEC `phi` (UNDISCH (basis_prefix
          CL_Model_natOps_cons_fresh [`env`, `mp`]))))) >> simp []),
    basis_goal "CL_Model_DivMod"
      (gen_tac >> basis_row 2 (Q.SPECL [`c0`, `A`]
        (UNDISCH (Q.SPEC `phi` (UNDISCH (basis_prefix
          CL_Model_divMod_cons_fresh [`env`, `^basis_mp_fst`]))))) >> simp []),
    basis_goal "CL_Model_EqLaw" eq_tac,
    basis_goal "CL_Model_RecRules" rec_tac,
    basis_goal "CL_Model_ReduceOps"
      (basis_row 2 (basis_scalar_row CL_Model_reduceOps_cons_fresh) >> simp []),
    basis_goal "CL_Model_TowerOk"
      (gen_tac >> basis_row 1 (basis_cons CL_Model_towerOk_cons_fresh) >> simp []),
    ALL_TAC];

val basis_rec_fresh_tac =
  gen_tac >> basis_row 2 (basis_cons CL_Model_recRules_cons_fresh) >> simp [];

val basis_eq_fresh_tac =
  basis_row 1 (basis_scalar_row CL_Model_eqLaw_cons_fresh) >>
  simp [];

(* Lean: ConLeche.Model.declStep_preserves_of_basis_cons  Model_BasisStep.lean:55 *)
Theorem CL_Model_declStep_preserves_of_basis_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
             c0 <> CL_ConstantInfo_defnInfo cv v hint) ==>
          CL_ConstantInfo_name c0 <> CL_natName ==>
          CL_ConstantInfo_name c0 <> CL_natZeroName ==>
          CL_ConstantInfo_name c0 <> CL_natSuccName ==>
          CL_eqName <> CL_ConstantInfo_name c0 ==>
          (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             c0 = CL_ConstantInfo_recInfo cv mI rP isK rules ==> rules = []) ==>
          (!(cv:CL_ConstantVal). c0 <> CL_ConstantInfo_axiomInfo cv) \/
          ~MEM (CL_ConstantInfo_name c0) CL_reduceOpNames ==>
          CL_Model_ConsHead env c0 A ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==> psi1 p = psi2 p) ==>
             A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
                 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                 psi
                 0
                 (CL_ConstantInfo_toConstantVal c0).type =
                 SOME ta) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)))
Proof
  basis_step_tac basis_rec_fresh_tac basis_eq_fresh_tac
QED

(* Lean: ConLeche.Model.declStep_preserves_of_basis_rec_cons  Model_BasisStep.lean:120 *)
Theorem CL_Model_declStep_preserves_of_basis_rec_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
             c0 <> CL_ConstantInfo_defnInfo cv v hint) ==>
          CL_ConstantInfo_name c0 <> CL_natName ==>
          CL_ConstantInfo_name c0 <> CL_natZeroName ==>
          CL_ConstantInfo_name c0 <> CL_natSuccName ==>
          CL_eqName <> CL_ConstantInfo_name c0 ==>
          (!(cv:CL_ConstantVal). c0 <> CL_ConstantInfo_axiomInfo cv) \/
          ~MEM (CL_ConstantInfo_name c0) CL_reduceOpNames ==>
          CL_Model_ConsHead env c0 A ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==> psi1 p = psi2 p) ==>
             A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
                 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                 psi
                 0
                 (CL_ConstantInfo_toConstantVal c0).type =
                 SOME ta) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (!(phi:CL_Name -> num).
                CL_Model_RecRules L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi)) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)))
Proof
  basis_step_tac (metis_tac []) basis_eq_fresh_tac
QED

(* Lean: ConLeche.Model.declStep_preserves_of_basis_cons_eqrow  Model_BasisStep.lean:178 *)
Theorem CL_Model_declStep_preserves_of_basis_cons_eqrow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
             c0 <> CL_ConstantInfo_defnInfo cv v hint) ==>
          CL_ConstantInfo_name c0 <> CL_natName ==>
          CL_ConstantInfo_name c0 <> CL_natZeroName ==>
          CL_ConstantInfo_name c0 <> CL_natSuccName ==>
          (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             c0 = CL_ConstantInfo_recInfo cv mI rP isK rules ==> rules = []) ==>
          (!(cv:CL_ConstantVal). c0 <> CL_ConstantInfo_axiomInfo cv) \/
          ~MEM (CL_ConstantInfo_name c0) CL_reduceOpNames ==>
          CL_Model_ConsHead env c0 A ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==> psi1 p = psi2 p) ==>
             A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
                 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                 psi
                 0
                 (CL_ConstantInfo_toConstantVal c0).type =
                 SOME ta) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             CL_Model_EqLaw L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)))
Proof
  basis_step_tac basis_rec_fresh_tac (metis_tac [])
QED
