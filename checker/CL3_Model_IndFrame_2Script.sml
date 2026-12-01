Theory CL3_Model_IndFrame_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Term_Subst
  CLT_SetTheory_Core CL_Semantics_Kit_1 CL3_Verify_Denote_TeleOpen_1 CL3_Model_IndTele_1 CL3_Model_IndFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem tower_getD_cons[local]:
  CL_List_getD (h::t) 0 d = h /\
  CL_List_getD (h::t) (SUC n) d = CL_List_getD t n d
Proof
  simp [CLT_PreludeTheory.CL_List_getD_def, oEL_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

Theorem tower_getD_append[local]:
  CL_List_getD (G ++ [A]) (LENGTH G) d = A /\
  (n < LENGTH G ==> CL_List_getD (G ++ [A]) n d = CL_List_getD G n d)
Proof
  simp [CLT_PreludeTheory.CL_List_getD_def, oEL_THM, EL_APPEND_EQN,
        CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.teleFitPA_of_tower  Model_IndFrame.lean:254 *)
Theorem CL_Model_teleFitPA_of_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(ws:CL_Term_Term list) (rho:num -> 'V).
          LENGTH ws = k ==>
          (!(n:num).
             n < k ==>
             L.Mem (CL_Semantics_interp L rho (CL_List_getD ws n CL_Term_instInhabitedTerm))
               (CL_Semantics_interp L (CL_Model_chain L rho (TAKE n ws))
                  (CL_List_getD Gamma (k - 1 - n) CL_Term_instInhabitedTerm))) ==>
          CL_Model_TeleFitPA L rho TT ws (CL_Term_Term_instSeq ws (k - 1) R)))
Proof
  gen_tac >> disch_tac >> Induct_on `k`
  >- (simp [Once CL_Model_PiTeleAV_cases, CL_Term_Term_instSeq_def,
            CL_Model_TeleFitPA_nil]) >>
  rpt strip_tac >>
  `CL_Model_PiTeleAV (k + 1) TT Gamma R` by fs [ADD1] >>
  drule_then strip_assume_tac CL_Model_PiTeleAV_succ_inv >>
  gvs [] >> Cases_on `ws` >> fs [] >>
  rename1 `LENGTH ws = k` >>
  rename1 `CL_Model_PiTeleAV k B G R` >>
  rename1 `CL_Term_Term_pi A B` >>
  rename1 `h :: ws` >>
  `LENGTH G = k` by metis_tac [CL_Model_PiTeleAV_length] >>
  irule CL_Model_TeleFitPA_cons >> conj_tac
  >- (`CL_List_getD (G ++ [A]) k CL_Term_instInhabitedTerm = A` by
         metis_tac [tower_getD_append] >>
      qpat_x_assum `!n. n < SUC k ==> _` (qspec_then `0` mp_tac) >>
      simp [tower_getD_cons, CL_Model_chain_def, CL_Model_consN_def]) >>
  simp [CL_Term_Term_instSeq_def] >>
  qpat_x_assum `!TT Gamma R. _` irule >>
  simp [] >> qexists_tac `CL_Model_ctxInstAtAV h 0 G` >>
  reverse conj_tac
  >- (qpat_x_assum `CL_Model_PiTeleAV k B G R` (mp_tac o MATCH_MP CL_Model_PiTeleAV_inst) >>
      disch_then (qspecl_then [`h`, `0`] mp_tac) >> simp []) >>
  simp [] >> rpt strip_tac >>
  `k - 1 - n < LENGTH G /\ LENGTH G - 1 - (k - 1 - n) = n /\
   k - SUC n = k - 1 - n /\ SUC n < SUC k /\ n <= LENGTH ws` by
    (fs [] >> numLib.ARITH_TAC) >>
  `LENGTH (TAKE n ws) = n` by simp [LENGTH_TAKE] >>
  `CL_Semantics_shiftE n 0 (CL_Model_chain L rho (TAKE n ws)) = rho` by
    simp [FUN_EQ_THM, CL_Semantics_shiftE_def, CL_Model_chain_ge] >>
  `CL_Model_chain L rho (h :: TAKE n ws) =
   CL_Semantics_instE n (CL_Semantics_interp L rho h) (CL_Model_chain L rho (TAKE n ws))` by
    simp [CL_Model_chain_cons_eq_instE] >>
  qpat_x_assum `!n. n < SUC k ==> _` (qspec_then `SUC n` mp_tac) >>
  simp [CL_Model_ctxInstAtAV_getD, CL_Semantics_interp_inst,
        tower_getD_cons, tower_getD_append]
QED
