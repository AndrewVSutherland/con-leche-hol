Theory CL3_Model_NatStep_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Kernel_CoreDefs CL_Semantics_Interp_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Kernel_Basis_Names CLT_Semantics_WellDenoted
  CL_Verify_Denote_Lemmas_1 CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_CoreDefs CL_Kernel_Name_1
  CLT_Rules_Rel CLT_Model_Rules_Inputs CLT_Verify_Denote CL3_Verify_EnvGuards_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatSem_1
  CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6
  CL3_Model_NatSem_7 CL3_Model_NatSem_8 CL3_Model_NatWf_1 CL3_Model_NatWf_2 CL3_Model_NatWf_3 CL3_Model_NatWf_4
  CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_NatStep_1 CL3_Model_NatStep_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The two possible shapes of a binary operation's reduct. *)
Theorem natOpRow_close_nat[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_natLitSupported env /\ CL_Model_NatHeads L env m phi /\
  (!rho. CL_Semantics_interp L rho ea =
         CL_Semantics_interp L rho (CL_Model_natLit L env m phi k)) ==>
  ?ra. CL_Verify_denote m env phi d (CL_Expr_lit (CL_Literal_natVal k)) = SOME ra /\
       (!rho. CL_Semantics_WellDenoted L rho ea ==>
              CL_Semantics_WellDenoted L rho ra /\
              CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ra)
Proof
  strip_tac >> qexists_tac ‘CL_Model_natLit L env m phi k’ >>
  metis_tac [CL_Model_denote_natLit_spine, CL_Model_natLit_facts]
QED

Theorem natOpRow_close_bool[local]:
  CL_Model_EnvModel L env m /\
  (?ci. CL_Env_findQ env CL_boolTrueName = SOME ci /\
        (CL_ConstantInfo_toConstantVal ci).levelParams = []) /\
  (?ci. CL_Env_findQ env CL_boolFalseName = SOME ci /\
        (CL_ConstantInfo_toConstantVal ci).levelParams = []) /\
  (!rho. CL_Semantics_interp L rho ea =
         CL_Semantics_interp L rho (m (if b then CL_boolTrueName else CL_boolFalseName) phi)) ==>
  ?ra. CL_Verify_denote m env phi d
         (CL_Expr_const (if b then CL_boolTrueName else CL_boolFalseName) []) = SOME ra /\
       (!rho. CL_Semantics_WellDenoted L rho ea ==>
              CL_Semantics_WellDenoted L rho ra /\
              CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ra)
Proof
  Cases_on ‘b’ >> simp [] >> strip_tac
  >| [qexists_tac ‘m CL_boolTrueName phi’, qexists_tac ‘m CL_boolFalseName phi’] >>
  qpat_x_assum ‘CL_Model_EnvModel _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModel_def]) >>
  metis_tac [CL_Model_denote_levelless_const]
QED

Theorem natOpRow_char_aux_inj[local]:
  !a b. a < 55296 /\ b < 55296 ==>
        (CL_Char_ofNatAux a = CL_Char_ofNatAux b <=> a = b)
Proof
  rpt strip_tac >>
  ‘CL_Char_toNat (CL_Char_ofNatAux a) = a’ by
    simp [GSYM (CONJUNCT2 CL_Char_bij)] >>
  ‘CL_Char_toNat (CL_Char_ofNatAux b) = b’ by
    simp [GSYM (CONJUNCT2 CL_Char_bij)] >>
  metis_tac []
QED

(* Compute only closed comparisons, preserving the abstract operation names. *)
val nat_names = [“CL_natPredName”,
                 “CL_natAddName”,
                 “CL_natSubName”,
                 “CL_natMulName”,
                 “CL_natPowName”,
                 “CL_natBeqName”,
                 “CL_natBleName”,
                 “CL_natDivName”,
                 “CL_natModName”,
                 “CL_natGcdName”,
                 “CL_natLandName”,
                 “CL_natLorName”,
                 “CL_natXorName”,
                 “CL_natShiftLeftName”,
                 “CL_natShiftRightName”];
val nat_name_neqs =
  List.concat (map (fn a =>
    List.mapPartial (fn b => if aconv a b then NONE
      else SOME (CONV_RULE (RAND_CONV (SIMP_CONV (srw_ss ()) [natOpRow_char_aux_inj]))
                 (EVAL (mk_eq (a,b))))) nat_names) nat_names);

(* Lean: ConLeche.Model.natOpRow_of  Model_NatStep.lean:107 *)
Theorem CL_Model_natOpRow_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num). CL_Model_Rules_NatOpRow L env (FST mp) phi))
Proof
  simp [CL_Model_Rules_NatOpRow_def] >> rpt strip_tac >>
  ‘MEM c (CL_natOpDeps c)’ by
    (qpat_x_assum ‘MEM c CL_Rules_natBinOpNames’ mp_tac >>
     simp [CL_Rules_natBinOpNames_def, CL_natDivModNames_def] >> strip_tac >>
     gvs (CL_natOpDeps_def :: nat_name_neqs)) >>
  ‘CL_Model_NatOpGuardLaw env’ by metis_tac [CL_Model_natOpGuardLaw_of] >>
  qpat_x_assum ‘CL_Model_NatOpGuardLaw env’
    (mp_tac o Q.SPEC ‘c’ o REWRITE_RULE [CL_Model_NatOpGuardLaw_def]) >>
  impl_tac >- (fs [CL_Rules_natBinOpNames_def, CL_natOpNames_def] >> metis_tac []) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  drule CL_natOpGuard_inv >> strip_tac >>
  drule CL_natOpDepsOk_inv >> disch_then (qspec_then ‘c’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Expr_app (CL_Expr_app _ _) _) = SOME _’
    (strip_assume_tac o MATCH_MP CL_Verify_denote_app_inv) >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Expr_app _ _) = SOME _’
    (strip_assume_tac o MATCH_MP CL_Verify_denote_app_inv) >>
  ‘CL_Verify_denote (FST mp) env phi d wa = SOME (CL_Model_natLit L env (FST mp) phi n1)’ by
    metis_tac [CL_Model_denote_rawNatLit] >>
  ‘CL_Verify_denote (FST mp) env phi d wb = SOME (CL_Model_natLit L env (FST mp) phi n2)’ by
    metis_tac [CL_Model_denote_rawNatLit] >>
  ‘CL_Verify_denote (FST mp) env phi d (CL_Expr_const c []) = SOME ((FST mp) c phi)’ by
    metis_tac [CL_Model_denote_levelless_const] >>
  gvs [] >>
  qpat_x_assum ‘CL_Model_EnvModelM _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  qpat_x_assum ‘MEM c CL_Rules_natBinOpNames’ mp_tac >>
  simp [CL_Rules_natBinOpNames_def, CL_natDivModNames_def] >> strip_tac >>
  gvs (CL_natOpResult_def :: nat_name_neqs)
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_add])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_sub])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_mul])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_pow])
  >- (irule natOpRow_close_bool >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_beq])
  >- (irule natOpRow_close_bool >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_ble])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_div])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_mod])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_gcd])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_land])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_lor])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_xor])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_shiftLeft])
  >- (irule natOpRow_close_nat >>
      simp [CL_Semantics_interp_app] >>
      metis_tac [CL_Model_natOpV_shiftRight])
QED
