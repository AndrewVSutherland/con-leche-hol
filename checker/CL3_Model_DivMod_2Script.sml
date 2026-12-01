Theory CL3_Model_DivMod_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_StdAxioms
  CL3_Model_Env_Laws_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_DivMod_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reduceOps_find_cons_ne[local]:
  !env c0 c. c <> CL_ConstantInfo_name c0 ==>
    CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> c =
    CL_Env_findQ env c
Proof
  rw [CL_Env_findQ_def, FIND_thm] >> metis_tac []
QED

(* Lean: ConLeche.Model.reduceOps_entry_cons  Model_DivMod.lean:280 *)
Theorem CL_Model_reduceOps_entry_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_ReduceOps L env m ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
             (!(c:CL_Name).
                MEM c CL_reduceOpNames ==>
                c <> CL_ConstantInfo_name c0 ==>
                (!(cv:CL_ConstantVal).
                   CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |> c =
                     SOME (CL_ConstantInfo_axiomInfo cv) ==>
                   CL_ConstantVal_matchesPin cv (CL_reduceOpCvA c) ==>
                   IS_SOME
                     (CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |>
                        (CL_reduceElemName c)) /\
                   (!(psi:CL_Name -> num) (rho:num -> 'V) (x:'V).
                      L.Mem x (CL_Semantics_interp L rho (m2 (CL_reduceElemName c) psi)) ==>
                      CL_SetTheory_app L (CL_Semantics_interp L rho (m2 c psi)) x = x))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Env_findQ env c = SOME (CL_ConstantInfo_axiomInfo cv)` by
    (drule (Q.SPECL [`env`, `c0`, `c`] reduceOps_find_cons_ne) >> disch_then (fn th => fs [th])) >>
  qpat_x_assum `CL_Model_ReduceOps L env m` mp_tac >>
  rewrite_tac [CL_Model_ReduceOps_def] >>
  disch_then (qspec_then `c` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `cv` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  `CL_reduceElemName c <> CL_ConstantInfo_name c0` by
    (strip_tac >> gvs [] >> metis_tac [optionTheory.IS_SOME_DEF]) >>
  conj_tac >-
    (drule (Q.SPECL [`env`, `c0`, `CL_reduceElemName c`] reduceOps_find_cons_ne) >>
     disch_then (fn th => fs [th])) >>
  fs [CL_Verify_acvalWith_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.reduceOps_cons_fresh  Model_DivMod.lean:326 *)
Theorem CL_Model_reduceOps_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_ReduceOps L env m ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(cv:CL_ConstantVal). c0 <> CL_ConstantInfo_axiomInfo cv) \/
          ~MEM (CL_ConstantInfo_name c0) CL_reduceOpNames ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
             CL_Model_ReduceOps L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  rewrite_tac [CL_Model_ReduceOps_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `c <> CL_ConstantInfo_name c0` by
    (strip_tac >> gvs [CL_Env_findQ_def, FIND_thm] >> metis_tac []) >>
  metis_tac [CL_Model_reduceOps_entry_cons]
QED
