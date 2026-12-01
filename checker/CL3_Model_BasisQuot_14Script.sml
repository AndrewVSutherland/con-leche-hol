Theory CL3_Model_BasisQuot_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_SetTheory_Derive_Pt CLT_Verify_Level CLT_Verify_EnvPreds
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Quot CLT_Kernel_Basis_Builder CLT_Kernel_Basis
  CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Model_Currency CLT_Verify_Denote
  CL3_Verify_Denote_Pinned_1 CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisStep_1 CL3_Model_BasisStep_2
  CL3_Semantics_Interp_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5
  CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
  CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.quotSound_eqLaws  Model_BasisQuot.lean:1615 *)
Theorem CL_Model_quotSound_eqLaws:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Verify_EqStored env ==>
       (!(psi:CL_Name -> num).
          (!(rho:num -> 'V) (TT:'V) (x:'V) (y:'V).
             L.Mem TT (CL_SetTheory_univ L (psi CL_uN)) ==>
             L.Mem x TT ==>
             L.Mem y TT ==>
             CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_Semantics_interp L rho
                        (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN])))
                     TT)
                  x)
               y =
               CL_SetTheory_eqv L x y) /\
          (!(rho:num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
             CL_Semantics_WellDenoted L rho Aa ==>
             CL_Semantics_WellDenoted L rho la ==>
             CL_Semantics_WellDenoted L rho ra ==>
             L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L (psi CL_uN)) ==>
             L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho Aa) ==>
             L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho Aa) ==>
             CL_Semantics_WellDenoted L rho
               (CL_Term_Term_app
                  (CL_Term_Term_app
                     (CL_Term_Term_app
                        (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]))
                        Aa)
                     la)
                  ra) /\
             L.Mem
               (CL_Semantics_interp L rho
                  (CL_Term_Term_app
                     (CL_Term_Term_app
                        (CL_Term_Term_app
                           (FST mp CL_eqName
                              (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]))
                           Aa)
                        la)
                     ra))
               (CL_SetTheory_univZero L))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> disch_tac >> gen_tac >>
  `CL_Model_EqLaw L env (FST mp)` by fs [CL_Model_EnvModelM_def] >>
  qpat_x_assum `CL_SetTheory L` (fn hs =>
    qpat_x_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
      qpat_x_assum `CL_Model_EqLaw L env (FST mp)` (fn he =>
        qpat_x_assum `CL_Verify_EqStored env` (fn hp =>
          let val (_,args) = strip_comb (concl hm)
              val h = SPECL (tl args) (MATCH_MP CL_Model_EqLaw_at hs)
          in qspec_then `CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]`
               mp_tac (MP (MP (MP h hm) he) hp)
          end)))) >>
  `CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN] (CL_Verify_eqLp env) = psi CL_uN`
    by simp [CL_Level_substFn_def, CL_Level_eval_def] >>
  simp []
QED

Theorem quotSound_shape[local]:
  (!cv hint v. CL_quotSoundA <> CL_ConstantInfo_defnInfo cv v hint) /\
  (!cv caps. CL_quotSoundA <> CL_ConstantInfo_indInfo cv caps) /\
  (!cv mI rP isK rules. CL_quotSoundA <> CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  (!cv nP nF iT. CL_quotSoundA <> CL_ConstantInfo_ctorInfo cv nP nF iT)
Proof
  simp [CL_quotSoundA_def]
QED

Theorem quotSound_name_facts[local]:
  ~CL_natOpName (CL_ConstantInfo_name CL_quotSoundA) /\
  CL_ConstantInfo_name CL_quotSoundA <> CL_natName /\
  CL_ConstantInfo_name CL_quotSoundA <> CL_natZeroName /\
  CL_ConstantInfo_name CL_quotSoundA <> CL_natSuccName /\
  CL_eqName <> CL_ConstantInfo_name CL_quotSoundA /\
  ~MEM (CL_ConstantInfo_name CL_quotSoundA) CL_reduceOpNames /\
  CL_pinnedInfo (CL_ConstantInfo_name CL_quotSoundA) = CL_quotSoundA /\
  (!psi. CL_Verify_pinnedStructT (CL_ConstantInfo_name CL_quotSoundA) psi = SOME CL_Term_Term_prf)
Proof
  rpt conj_tac >> TRY gen_tac >> EVAL_TAC
QED

(* Lean: ConLeche.Model.extendQuotSound  Model_BasisQuot.lean:1638 *)
Theorem CL_Model_extendQuotSound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
       CL_Verify_EqStored env ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_quotSoundA) = NONE ==>
       CL_EnvWF <| consts := (CL_quotSoundA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_quotSoundA :: env.consts) ; tables := env.tables |>
            ex))
Proof
  rpt strip_tac >>
  `!psi. CL_Verify_denote
      (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_quotSoundA) (\_. CL_Term_Term_prf))
      <| consts := CL_quotSoundA :: env.consts; tables := env.tables |>
      psi 0 (CL_ConstantInfo_toConstantVal CL_quotSoundA).type =
      SOME (CL_Model_quotSoundTy
        (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_uN]))
        (psi CL_uN))`
    by (rpt strip_tac >> irule CL_Model_denote_quotSoundA_type >> metis_tac []) >>
  irule CL_Model_coverTo_cons >>
  asm_simp_tac (srw_ss()) [quotSound_shape] >>
  qexists_tac `\_:CL_Name -> num. CL_Term_Term_prf` >>
  asm_simp_tac bool_ss [quotSound_shape] >>
  irule CL_Model_declStep_preserves_of_basis_cons >>
  asm_simp_tac (srw_ss()) [quotSound_shape, quotSound_name_facts, CL_Semantics_WellDenoted_def] >>
  rpt conj_tac >> FIRST
  [irule CL_Model_ConsHead_ofBasis >>
     asm_simp_tac (srw_ss()) [quotSound_name_facts, quotSound_shape,
       CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def],
   rpt strip_tac >> irule CL_Model_quotSoundTy_wellDenoted >>
     metis_tac [CL_Model_quotSound_eqLaws],
   rpt strip_tac >> simp [CL_Semantics_interp_prf] >>
     irule CL_Model_quotSoundTy_mem >> metis_tac [CL_Model_quotSound_eqLaws]]
QED
