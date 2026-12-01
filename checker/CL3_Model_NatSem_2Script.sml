Theory CL3_Model_NatSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Semantics_Interp_1 CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1 CLT3_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1 CLT_Verify_Denote CL3_Verify_EnvGuards_1
  CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_NatSem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natAddName_ne_pred[local]:
  CL_natAddName <> CL_natPredName
Proof
  simp [CL_natAddName_def, CL_natPredName_def, CL_Str_11]
QED

Theorem natAdd_cons_one[local]:
  CL_Semantics_cons y (CL_Semantics_cons x rho) 1 = x
Proof
  REWRITE_TAC [ONE, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.natOpV_add  Model_NatSem.lean:151 *)
Theorem CL_Model_natOpV_add:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natAddName = SOME ci ==>
          (!(rho:num -> 'V) (a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natAddName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a + b)))))
Proof
  rpt strip_tac >>
  `CL_natOpGuard env CL_natAddName /\
   EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natAddName) /\
   (!eq. MEM eq (CL_natOpEquations 0 CL_natAddName) ==>
     ?lt rt. CL_Verify_denote m env phi 2 (FST eq) = SOME lt /\
             CL_Verify_denote m env phi 2 (SND eq) = SOME rt /\
             !r x y. L.Mem x (CL_Semantics_interp L r (m CL_natName phi)) ==>
                     L.Mem y (CL_Semantics_interp L r (m CL_natName phi)) ==>
               CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x r)) lt =
               CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x r)) rt)` by
    (qpat_x_assum `CL_Model_NatOps _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_NatOps_def]) >>
     disch_then (qspec_then `CL_natAddName` mp_tac) >>
     simp [CL_natOpNames_def] >> disch_then (qspec_then `ci` mp_tac) >> simp []) >>
  `CL_natLitSupported env` by metis_tac [CL_natOpGuard_inv] >>
  `MEM CL_natAddName (CL_natOpDeps CL_natAddName)` by
    simp [CL_natOpDeps_def, natAddName_ne_pred] >>
  `!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natAddName []) =
       SOME (m CL_natAddName phi)` by
    metis_tac [CL_natOpDepsOk_inv, CL_Model_denote_levelless_const] >>
  `(!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natZeroName []) =
        SOME (m CL_natZeroName phi)) /\
   (!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natSuccName []) =
        SOME (m CL_natSuccName phi))` by
    (drule CL_natLitSupported_inv >> strip_tac >>
     metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def]) >>
  `!n x y. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
           CL_Semantics_interp L rho (m n phi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  qpat_x_assum `!eq. MEM eq (CL_natOpEquations _ _) ==> _` mp_tac >>
  simp [CL_natOpEquations_def, natAddName_ne_pred, DISJ_IMP_THM, FORALL_AND_THM,
        CL_Verify_denote_app, CL_Verify_denote_fvar] >>
  strip_tac >>
  `!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
              (CL_Semantics_interp L rho (m CL_natName phi))` by
    metis_tac [CL_Model_natLit_mem] >>
  `CL_Model_natLit L env m phi 0 = m CL_natZeroName phi` by
    metis_tac [CL_Model_natLit_zero] >>
  `!n. CL_Model_natLit L env m phi (SUC n) =
       CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)` by
    metis_tac [CL_Model_natLit_succ, ADD1] >>
  qpat_x_assum `!r x y. _ ==> _ ==> CL_Semantics_interp _ _ (CL_Term_Term_app _ _) =
                                    CL_Semantics_interp _ _ (CL_Term_Term_bvar _)`
    (qspec_then `rho` mp_tac) >>
  qpat_x_assum `!r x y. _ ==> _ ==> CL_Semantics_interp _ _ (CL_Term_Term_app _ _) =
                                    CL_Semantics_interp _ _ (CL_Term_Term_app _ _)`
    (qspec_then `rho` mp_tac) >>
  simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
        CL_Semantics_cons_def, natAdd_cons_one] >>
  strip_tac >> strip_tac >>
  Induct_on `b` >> simp [ADD_CLAUSES, CL_Semantics_interp_app] >>
  metis_tac []
QED
