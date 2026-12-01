Theory CL3_Model_NatSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Kernel_Expr CL_Verify_Denote_1 CLT_Kernel_CoreDefs
  CLT_Verify_Level CL_Semantics_LitStep_1 CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Semantics_WellDenoted
  CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CLT3_Kernel_CoreDefs CL_Semantics_Interp_1
  CLT_SetTheory_Derive_Graphs CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Verify_EnvGuards_1 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natLit  Model_NatSem.lean:44 *)
Definition CL_Model_natLit_def:
  (CL_Model_natLit : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (n:num) =
    CL_Verify_natLitT (m CL_natZeroName phi) (m CL_natSuccName phi) n
End

Theorem natSem_substFn_nil[local]:
  !phi. CL_Level_substFn phi [] [] = phi
Proof
  simp [FUN_EQ_THM, CL_Level_substFn_def]
QED

(* Lean: ConLeche.Model.denote_natLit_spine  Model_NatSem.lean:51 *)
Theorem CL_Model_denote_natLit_spine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_natLitSupported env ==>
       (!(d:num) (n:num).
          CL_Verify_denote m env phi d (CL_Expr_lit (CL_Literal_natVal n)) =
            SOME (CL_Model_natLit L env m phi n)))
Proof
  simp [CL_Verify_denote_natLit, natSem_substFn_nil, CL_Model_natLit_def]
QED

(* Lean: ConLeche.Model.natLit_succ  Model_NatSem.lean:59 *)
Theorem CL_Model_natLit_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(n:num).
          CL_Model_natLit L env m phi (n + 1) =
            CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)))
Proof
  simp [CL_Model_natLit_def, GSYM ADD1, CL_Verify_natLitT_def]
QED

(* Lean: ConLeche.Model.natLit_zero  Model_NatSem.lean:64 *)
Theorem CL_Model_natLit_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==> CL_Model_natLit L env m phi 0 = m CL_natZeroName phi)
Proof
  simp [CL_Model_natLit_def, CL_Verify_natLitT_def]
QED

(* Lean: ConLeche.Model.natLit_facts  Model_NatSem.lean:68 *)
Theorem CL_Model_natLit_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatHeads L env m phi ==>
       CL_natLitSupported env ==>
       (!(rho:num -> 'V) (n:num).
          CL_Semantics_WellDenoted L rho (CL_Model_natLit L env m phi n) /\
          L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
            (CL_Semantics_interp L rho (m CL_natName phi))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_NatHeads _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_NatHeads_def, natSem_substFn_nil]) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (strip_assume_tac o Q.SPEC `rho`) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModel_def]) >>
  PURE_REWRITE_TAC [CL_Model_natLit_def] >>
  metis_tac [CL_Semantics_natLit_factsAV]
QED

(* Lean: ConLeche.Model.natLit_mem  Model_NatSem.lean:85 *)
Theorem CL_Model_natLit_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatHeads L env m phi ==>
       CL_natLitSupported env ==>
       (!(rho:num -> 'V) (n:num).
          L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
            (CL_Semantics_interp L rho (m CL_natName phi))))
Proof
  metis_tac [CL_Model_natLit_facts]
QED

(* Lean: ConLeche.Model.natEq_value  Model_NatSem.lean:95 *)
Theorem CL_Model_natEq_value:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       (!(c:CL_Name).
          MEM c CL_natOpNames ==>
          (!(ci:CL_ConstantInfo).
             CL_Env_findQ env c = SOME ci ==>
             (!(eq:CL_Expr # CL_Expr).
                MEM eq (CL_natOpEquations 0 c) ==>
                (!(L1:CL_Term_Term) (R:CL_Term_Term).
                   CL_Verify_denote m env phi 2 (FST eq) = SOME L1 ==>
                   CL_Verify_denote m env phi 2 (SND eq) = SOME R ==>
                   (!(rho:num -> 'V) (x:'V) (y:'V).
                      L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                      L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                      CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) L1 =
                        CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) R))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_NatOps _ _ _ _`
    (mp_tac o Q.SPEC `c` o REWRITE_RULE [CL_Model_NatOps_def]) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (mp_tac o Q.SPEC `ci`) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `!eq. MEM eq (CL_natOpEquations _ _) ==> _`
    (mp_tac o Q.SPEC `eq`) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  strip_tac >>
  metis_tac [SOME_11]
QED

(* Lean: ConLeche.Model.natOpV_bin_of_clauses  Model_NatSem.lean:116 *)
Theorem CL_Model_natOpV_bin_of_clauses:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(opv:'V) (rho:num -> 'V) (res:num -> num -> num).
          (!(a:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L opv (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (m CL_natZeroName phi)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (res a 0))) ==>
          (!(a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L opv (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (res a b)) ==>
             CL_SetTheory_app L
               (CL_SetTheory_app L opv (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natSuccName phi))
                  (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b))) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (res a (b + 1)))) ==>
          (!(a:num) (b:num).
             CL_SetTheory_app L
               (CL_SetTheory_app L opv (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi b)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (res a b)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  Induct_on `b`
  >- fs [CL_Model_natLit_zero] >>
  fs [CL_Model_natLit_def, CL_Verify_natLitT_def, CL_Semantics_interp_app,
      GSYM ADD1] >>
  metis_tac []
QED
