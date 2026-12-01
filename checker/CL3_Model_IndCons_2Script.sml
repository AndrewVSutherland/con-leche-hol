Theory CL3_Model_IndCons_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_WellDenoted
  CLT_Model_Env_Laws CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Denote
  CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_BasisCons_1
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3
  CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_IndCons_1 CL3_Verify_Extend_Sibs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ind_cons_core_model[local]:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  ~MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames /\
  CL_Model_ConsHead env c0 A /\
  (!p1 p2. (!p. MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==>
                p1 p = p2 p) ==> A p1 = A p2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  strip_tac >> fs [CL_Model_ConsHead_def, CL_Model_EnvModel_def] >>
  rpt conj_tac
  >- (rpt gen_tac >> Cases_on `n = CL_ConstantInfo_name c0` >>
      fs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne])
  >- (irule (Q.SPECL [`env`,`m`,
        `CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A`,`c0`]
        CL_Model_basisPinnedTT_consFresh) >> simp [CL_Verify_acvalWith_ne])
  >- (irule CL_Verify_ProjOkT_cons >> simp [])
  >- (irule CL_RecCtorsStored_cons >> simp [])
  >- (mp_tac (Q.SPECL [`m`,`env`,`c0`,`A`] CL_Verify_acvalWith_params) >>
      asm_rewrite_tac [])
  >- (irule CL_Model_acvalWith_wellDenoted >> simp [])
QED

val old_acval = `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) #
                            'V CL_Model_LfpDatum list)`;

fun spec_model_cons old args th =
  Q.SPECL args (UNDISCH (Q.SPECL [`env`,old] (UNDISCH (Q.SPEC `L` th))))
  |> DISCH_ALL;

(* Lean: ConLeche.Model.declStep_preserves_of_ind_cons  Model_IndCons.lean:79 *)
Theorem CL_Model_declStep_preserves_of_ind_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
             c0 <> CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(cv:CL_ConstantVal). c0 <> CL_ConstantInfo_axiomInfo cv) ==>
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
  rpt strip_tac >>
  `CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
     (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)`
    by (irule ind_cons_core_model >> asm_rewrite_tac []) >>
  `CL_ConstantInfo_name c0 <> CL_natName /\
   CL_ConstantInfo_name c0 <> CL_natZeroName /\
   CL_ConstantInfo_name c0 <> CL_natSuccName /\
   CL_eqName <> CL_ConstantInfo_name c0`
    by metis_tac [CL_Model_ne_of_notReserved, CL_Model_reserved_natName,
                  CL_Model_reserved_natZeroName, CL_Model_reserved_natSuccName,
                  CL_Model_reserved_eqName] >>
  drule CL_not_mem_natOpNames_of >> strip_tac >>
  qpat_assum `CL_Model_EnvModelM L env (FST mp) (SND mp)`
    (STRIP_ASSUME_TAC o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_declStep_preserves_of_cons) >>
  PURE_REWRITE_TAC [CL_Model_coreCons_def] >>
  disch_then irule >> rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
    (Q.RENAME_TAC [`CL_Model_LeafReads _ _ _ (* g|sg *)`] >>
     rpt strip_tac >> metis_tac []),
    (Q.RENAME_TAC [`CL_Model_NatHeads _ _ _ _ (* g|sg *)`] >>
     mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_natHeads_cons_offNat) >>
      simp []),
    (Q.RENAME_TAC [`CL_Model_NatOps _ _ _ _ (* g|sg *)`] >>
     gen_tac >>
      mp_tac (Q.SPECL [`c0`,`A`] (UNDISCH (Q.SPEC `phi`
        (UNDISCH (Q.SPECL [`env`,`mp`]
          (UNDISCH (Q.SPEC `L` CL_Model_natOps_cons_fresh)))))) |> DISCH_ALL) >>
      simp []),
    (Q.RENAME_TAC [`CL_Model_DivMod _ _ _ _ (* g|sg *)`] >>
     gen_tac >>
      mp_tac (Q.SPECL [`c0`,`A`] (UNDISCH (Q.SPEC `phi`
        (UNDISCH (Q.SPECL [`env`,old_acval]
          (UNDISCH (Q.SPEC `L` CL_Model_divMod_cons_fresh)))))) |> DISCH_ALL) >>
      simp []),
    (Q.RENAME_TAC [`CL_Model_EqLaw _ _ _ (* g|sg *)`] >>
     mp_tac (Q.SPECL [`c0`,`A`] (UNDISCH (UNDISCH
        (Q.SPECL [`env`,old_acval] (UNDISCH (Q.SPEC `L` CL_Model_eqLaw_cons_fresh)))))
        |> DISCH_ALL) >> simp []),
    (Q.RENAME_TAC [`CL_Model_RecRules _ _ _ _ (* g|sg *)`] >>
     qpat_assum `!m2. CL_Model_EnvModel L _ m2 ==> _ ==>
                      !phi. CL_Model_RecRules L _ m2 phi`
        (qspec_then `CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A` mp_tac) >>
      simp []),
    (Q.RENAME_TAC [`CL_Model_ReduceOps _ _ _ (* g|sg *)`] >>
     mp_tac (Q.SPECL [`c0`,`A`] (UNDISCH (UNDISCH
        (Q.SPECL [`env`,old_acval] (UNDISCH (Q.SPEC `L` CL_Model_reduceOps_cons_fresh)))))
        |> DISCH_ALL) >> simp []),
    (Q.RENAME_TAC [`CL_Model_TowerOk _ _ _ _ (* g|sg *)`] >>
     mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_towerOk_cons_fresh) >> simp [])]
QED

(* Lean: ConLeche.Model.declStep_preserves_of_ind_member_cons  Model_IndCons.lean:145 *)
Theorem CL_Model_declStep_preserves_of_ind_member_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps). c0 = CL_ConstantInfo_indInfo cv caps) \/
          (?(cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name). c0 = CL_ConstantInfo_ctorInfo cv nP nF iT) ==>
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
  rpt strip_tac >>
  mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_declStep_preserves_of_ind_cons) >>
  disch_then irule >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_recRules_cons_fresh) >>
  gvs []
QED

(* Lean: ConLeche.Model.declStep_preserves_of_ind_rec_cons  Model_IndCons.lean:186 *)
Theorem CL_Model_declStep_preserves_of_ind_rec_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~MEM (CL_ConstantInfo_name c0) CL_reservedBasisNames ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             c0 = CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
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
  rpt strip_tac >>
  mp_tac (spec_model_cons `mp` [`c0`,`A`] CL_Model_declStep_preserves_of_ind_cons) >>
  disch_then irule >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >> gvs []
QED
