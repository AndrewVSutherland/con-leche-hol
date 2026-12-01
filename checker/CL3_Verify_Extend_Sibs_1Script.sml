Theory CL3_Verify_Extend_Sibs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Name CLT_Verify_EnvPreds
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem sibs_lookup_cons[local]:
  CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> n =
    (if CL_ConstantInfo_name c0 = n then SOME c0 else CL_Env_findQ env n)
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.RecCtorsStored.cons  Verify_Extend_Sibs.lean:24 *)
Theorem CL_RecCtorsStored_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo).
    CL_RecCtorsStored env ==>
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    (!(cvR:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c0 = CL_ConstantInfo_recInfo cvR mI rP isK rules ==>
       (!(r:CL_RecRule).
          MEM r rules ==>
          (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
             CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)))) ==>
    CL_RecCtorsStored <| consts := (c0 :: env.consts) ; tables := env.tables |>
Proof
  rw [CL_RecCtorsStored_def] >>
  qpat_x_assum `CL_Env_findQ <| consts := _; tables := _ |> n = _`
    (mp_tac o REWRITE_RULE [sibs_lookup_cons]) >>
  IF_CASES_TAC >> simp [] >> disch_tac >>
  `?cvj cnP cnF TT.
      CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)`
    by (FIRST [
          qpat_x_assum `!a b c d e. c0 = _ ==> _`
            (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac)
            >> asm_simp_tac (srw_ss ()) [] >> disch_then (qspec_then `r` mp_tac) >> asm_simp_tac (srw_ss ()) [],
          qpat_x_assum `!a b c d e f. CL_Env_findQ _ _ = _ ==> _`
            (qspecl_then [`n`,`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac)
            >> asm_simp_tac (srw_ss ()) [] >> disch_then (qspec_then `r` mp_tac) >> asm_simp_tac (srw_ss ()) []]) >>
  qexistsl_tac [`cvj`,`cnP`,`cnF`,`TT`] >>
  simp [sibs_lookup_cons] >> IF_CASES_TAC >> gvs []
QED
