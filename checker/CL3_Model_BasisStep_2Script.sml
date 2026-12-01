Theory CL3_Model_BasisStep_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_Extend_Sibs_1 CLT_Kernel_CoreDefs CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
  CL3_Model_RecRulesCons_5 CL3_Model_BasisStep_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Discharge a specialized theorem's premise from the current assumptions. *)
fun discharge_exact th (asl, _) =
  let
    fun discharge p =
      if List.exists (aconv p) asl then ASSUME p
      else if boolSyntax.is_conj p then
        let val (a,b) = boolSyntax.dest_conj p in CONJ (discharge a) (discharge b) end
      else if boolSyntax.is_eq p then REFL (lhs p)
      else raise Fail (term_to_string p)
  in MP th (discharge (fst (boolSyntax.dest_imp (concl th)))) end;

fun finish_exact th g =
  if aconv (concl th) (snd g) then ACCEPT_TAC th g
  else finish_exact (discharge_exact th g) g;

(* The fresh-row lemmas take the old model and the extended valuation. *)
fun use_model_row th prefix phi g =
  let
    val step = fn t => discharge_exact t g
    val e = Q.SPECL prefix (step (Q.SPEC `L` th))
    val e = step e
    val e = if null phi then e else Q.SPECL phi e
    val e = if null phi then e else
      (case List.find (fn a =>
        can (fn t => MP e (Q.SPECL phi (ASSUME t))) a) (fst g) of
        SOME a => MP e (Q.SPECL phi (ASSUME a))
      | NONE => raise Fail (term_to_string (concl e)))
    val e = if null phi andalso boolSyntax.is_imp (concl e) then
      step e else e
    val e = Q.SPECL [`c0`, `A`] e
    fun discharge_to_m2 t =
      if boolSyntax.is_forall (concl t) then t else discharge_to_m2 (step t)
    val e = Q.SPEC `CL_Verify_acvalWith (FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) (CL_ConstantInfo_name c0) A`
      (discharge_to_m2 e)
    val e = step (step e)
    val e = if boolSyntax.is_forall (concl e) then Q.SPEC `phi` e else e
  in ACCEPT_TAC e g end;

fun use_open_row g =
  let
    fun use_h a = finish_exact
      (Q.SPEC `CL_Verify_acvalWith (FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) (CL_ConstantInfo_name c0) A` (ASSUME a)) g
  in use_h (valOf (List.find (can use_h) (fst g))) end;

(* HOL stores only the valuation component of coreCons. *)
Theorem basis_cons_core_model[local]:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\
  CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  CL_Model_ConsHead env c0 A /\
  (!psi1 psi2. (!p. MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==>
                    psi1 p = psi2 p) ==> A psi1 = A psi2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  PURE_REWRITE_TAC [CL_Model_EnvModel_def, CL_Model_ConsHead_def] >>
  disch_then (fn th => EVERY (map ASSUME_TAC (CONJUNCTS th))) >>
  rpt conj_tac >|
  [first_assum ACCEPT_TAC,
   rpt gen_tac >> Cases_on `n = CL_ConstantInfo_name c0` >>
      fs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne],
   mp_tac (Q.SPECL [`env`, `m`,
        `CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A`, `c0`]
        CL_Model_basisPinnedTT_consFresh) >>
      asm_simp_tac bool_ss [CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self, EQ_SYM_EQ],
   metis_tac [CL_Verify_ProjOkT_cons],
   metis_tac [CL_RecCtorsStored_cons],
   finish_exact (Q.SPECL [`m`, `env`, `c0`, `A`] CL_Verify_acvalWith_params),
   finish_exact (Q.SPECL [`m`, `CL_ConstantInfo_name c0`, `A`]
        (UNDISCH (Q.SPEC `L` CL_Model_acvalWith_wellDenoted)))]
QED

(* Lean: ConLeche.Model.declStep_preserves_of_basis_cons_gen  Model_BasisStep.lean:233 *)
Theorem CL_Model_declStep_preserves_of_basis_cons_gen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          ~CL_natOpName (CL_ConstantInfo_name c0) ==>
          (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
             c0 <> CL_ConstantInfo_defnInfo cv v hint) ==>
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
                CL_Model_NatHeads L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi)) ==>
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
  rpt (gen_tac ORELSE disch_then (fn th => EVERY (map ASSUME_TAC (CONJUNCTS th)))) >>
  (fn g =>
    let
      val th = discharge_exact (Q.SPEC `L` CL_Model_declStep_preserves_of_cons) g
      val th = discharge_exact (Q.SPECL [`env`, `mp`] th) g
      val th = REWRITE_RULE [CL_Model_coreCons_def] (Q.SPECL [`c0`, `A`] th)
      fun finish_inputs t =
        if can (fn e => discharge_exact e g) t then finish_inputs (discharge_exact t g)
        else mp_tac t g
    in finish_inputs th end) >>
  `CL_Model_EnvModel (L:'V CL_SetTheory_ops) <| consts := c0 :: env.consts; tables := env.tables |>
     (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)`
    by (irule basis_cons_core_model >> asm_rewrite_tac []) >>
  qpat_x_assum `CL_Model_EnvModelM (L:'V CL_SetTheory_ops) env (FST mp) (SND mp)`
    (fn th => EVERY (map ASSUME_TAC (CONJUNCTS (REWRITE_RULE [CL_Model_EnvModelM_def] th))) >> assume_tac th) >>
  (fn g => EVERY (map ASSUME_TAC (CONJUNCTS (discharge_exact
      (Q.SPEC `CL_ConstantInfo_name c0` CL_not_mem_natOpNames_of) g))) g) >>
  (fn g =>
    let
      fun apply_row tac = impl_tac >- tac
    in
      (apply_row (rpt gen_tac >> disch_then (qx_choose_then `hint` assume_tac) >>
          qpat_x_assum `!cv v hint. c0 <> CL_ConstantInfo_defnInfo cv v hint`
            (qspecl_then [`cv`, `value`, `hint`] mp_tac) >>
          asm_simp_tac bool_ss [EQ_SYM_EQ]) >>
       apply_row use_open_row >>
       apply_row (gen_tac >> use_model_row CL_Model_natOps_cons_fresh [`env`, `mp`] [`phi`]) >>
       apply_row (gen_tac >> use_model_row CL_Model_divMod_cons_fresh [`env`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`] [`phi`]) >>
       apply_row (use_model_row CL_Model_eqLaw_cons_fresh [`env`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`] []) >>
       apply_row use_open_row >>
       apply_row (use_model_row CL_Model_reduceOps_cons_fresh [`env`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`] []) >>
       apply_row (gen_tac >> use_model_row CL_Model_towerOk_cons_fresh [`env`, `mp`] []) >>
       simp []) g
    end)
QED
