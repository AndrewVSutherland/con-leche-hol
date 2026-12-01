Theory CL3_Model_IndStageKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Term_Subst
  CLT_SetTheory_Core CL_Semantics_Kit_1 CL3_Model_IndTele_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleFitPA_to_chain  Model_IndStageKit.lean:27 *)
Theorem CL_Model_teleFitPA_to_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(ws:CL_Term_Term list) (rho:num -> 'V) (rest:CL_Term_Term).
          LENGTH ws = k ==>
          CL_Model_TeleFitPA L rho TT ws rest ==>
          (!(n:num).
             n < k ==>
             L.Mem (CL_Semantics_interp L rho (CL_List_getD ws n CL_Term_instInhabitedTerm))
               (CL_Semantics_interp L (CL_Model_chain L rho (TAKE n ws))
                  (CL_List_getD Gamma (k - 1 - n) CL_Term_instInhabitedTerm)))))
Proof
  gen_tac >> strip_tac >> Induct_on `k` >- simp [] >>
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac (REWRITE_RULE [GSYM ADD1] CL_Model_PiTeleAV_succ_inv) >>
  rpt gen_tac >> Cases_on `ws` >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _` mp_tac >>
  simp [Once CL_Model_TeleFitPA_cases] >> strip_tac >>
  drule_then assume_tac CL_Model_PiTeleAV_length >>
  Cases_on `n`
  >- fs [CL_List_getD_def, CL_Option_getD_def, oEL_def, oEL_THM,
         EL_APPEND_EQN, CL_Model_chain_def, CL_Model_consN_def] >>
  rename1 `SUC j < SUC k` >>
  rename1 `CL_Model_TeleFitPA L rho (CL_Term_Term_inst B w 0) ws rest` >>
  rename1 `CL_Model_PiTeleAV k B Delta R` >>
  `j < k /\ k - 1 - j < LENGTH Delta /\
   LENGTH (TAKE j ws) = j /\
   LENGTH Delta - 1 - (k - 1 - j) = j` by
    (fs [LENGTH_TAKE_EQ] >> decide_tac) >>
  `CL_Model_PiTeleAV k (CL_Term_Term_inst B w 0)
    (CL_Model_ctxInstAtAV w 0 Delta) (CL_Term_Term_inst R w k)` by
    (drule_then (qspecl_then [`w`, `0`] mp_tac) CL_Model_PiTeleAV_inst >> simp []) >>
  `CL_Semantics_shiftE j 0 (CL_Model_chain L rho (TAKE j ws)) = rho` by
    simp [FUN_EQ_THM, CL_Semantics_shiftE_def, CL_Model_chain_ge] >>
  `CL_Semantics_instE j (CL_Semantics_interp L rho w)
     (CL_Model_chain L rho (TAKE j ws)) = CL_Model_chain L rho (w::TAKE j ws)` by
    metis_tac [CL_Model_chain_cons_eq_instE] >>
  qpat_x_assum `!TT Gamma R. CL_Model_PiTeleAV k TT Gamma R ==> _`
    (qspecl_then [`CL_Term_Term_inst B w 0`, `CL_Model_ctxInstAtAV w 0 Delta`,
                  `CL_Term_Term_inst R w k`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`ws`, `rho`, `rest`] mp_tac) >>
  simp [] >> disch_then (qspec_then `j` mp_tac) >>
  simp [CL_Model_ctxInstAtAV_getD, CL_Semantics_interp_inst] >>
  simp [TAKE_def, CL_List_getD_def, oEL_def, oEL_THM, EL_APPEND_EQN,
        CL_Option_getD_def, GSYM ADD1]
QED
