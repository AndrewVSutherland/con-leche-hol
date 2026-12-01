Theory CL3_Model_IndFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL_Semantics_Interp_1 CLT_Term_Subst CL_Semantics_Kit_1
  CL_Term_Subst_1 CLT_Semantics_Sat CL3_Model_IndTele_1 CL3_Verify_Denote_TeleOpen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.chain  Model_IndFrame.lean:39 *)
Definition CL_Model_chain_def:
  (CL_Model_chain : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (ws:CL_Term_Term list) =
    CL_Model_consN (MAP (CL_Semantics_interp L rho) ws) rho
End

Theorem indframe_consN_shift[local]:
  !xs (rho:num -> 'a) i. CL_Model_consN xs rho (i + LENGTH xs) = rho i
Proof
  Induct >- simp [CL_Model_consN_def] >>
  simp_tac bool_ss [CL_Model_consN_def, LENGTH] >>
  rpt gen_tac >>
  once_rewrite_tac [numLib.DECIDE ``!i n:num. i + SUC n = SUC i + n``] >>
  asm_simp_tac bool_ss [CL_Semantics_cons_def]
QED

Theorem indframe_consN_lookup[local]:
  !xs (rho:num -> 'a) i.
    i < LENGTH xs ==> oEL (LENGTH xs - 1 - i) xs = SOME (CL_Model_consN xs rho i)
Proof
  Induct >- simp [] >>
  simp_tac bool_ss [CL_Model_consN_def, LENGTH] >> rpt strip_tac >>
  rename1 `oEL _ (h::xs) = SOME (CL_Model_consN xs (CL_Semantics_cons h rho) i)` >>
  Cases_on `i < LENGTH xs` >-
    (`SUC (LENGTH xs) - 1 - i = SUC (LENGTH xs - 1 - i)` by decide_tac >>
     asm_simp_tac bool_ss [oEL_def, numTheory.NOT_SUC, SUC_SUB1]) >>
  `i = LENGTH xs` by decide_tac >>
  `SUC (LENGTH xs) - 1 - i = 0` by decide_tac >>
  `CL_Model_consN xs (CL_Semantics_cons h rho) (LENGTH xs) = h` by
    (qspecl_then [`xs`, `CL_Semantics_cons h rho`, `0`] mp_tac indframe_consN_shift >>
     simp [CL_Semantics_cons_def]) >>
  asm_simp_tac bool_ss [oEL_def]
QED

(* Lean: ConLeche.Model.chain_ge  Model_IndFrame.lean:46 *)
Theorem CL_Model_chain_ge:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list) (i:num).
       LENGTH ws <= i ==> CL_Model_chain L rho ws i = rho (i - LENGTH ws))
Proof
  rpt strip_tac >>
  qspecl_then [`MAP (CL_Semantics_interp L rho) ws`, `rho`, `i - LENGTH ws`]
    mp_tac indframe_consN_shift >>
  simp [GSYM CL_Model_chain_def] >>
  `i - LENGTH ws + LENGTH ws = i` by decide_tac >> simp []
QED

Theorem indframe_oEL_map[local]:
  !f xs i. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  gen_tac >> Induct >> simp [oEL_def] >> rw [oEL_def]
QED

Theorem indframe_getD_EL[local]:
  !xs i d. i < LENGTH xs ==> CL_List_getD xs i d = EL i xs
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.chain_lt  Model_IndFrame.lean:55 *)
Theorem CL_Model_chain_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list) (i:num).
       i < LENGTH ws ==>
       CL_Model_chain L rho ws i =
         CL_Semantics_interp L rho (CL_List_getD ws (LENGTH ws - 1 - i) CL_Term_instInhabitedTerm))
Proof
  rpt strip_tac >>
  qspecl_then [`MAP (CL_Semantics_interp L rho) ws`, `rho`, `i`]
    mp_tac indframe_consN_lookup >>
  simp [GSYM CL_Model_chain_def, CL_List_getD_def, indframe_oEL_map] >>
  Cases_on `oEL (LENGTH ws - (i + 1)) ws` >> simp [CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.chain_tail  Model_IndFrame.lean:71 *)
Theorem CL_Model_chain_tail:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list) (i:num).
       i < LENGTH ws ==>
       (\(j:num). CL_Model_chain L rho ws (j + i + 1)) = CL_Model_chain L rho (TAKE (LENGTH ws - 1 - i) ws))
Proof
  simp_tac bool_ss [FUN_EQ_THM] >> rpt strip_tac >>
  rename1 `CL_Model_chain L rho ws (j + i + 1) = _` >>
  qabbrev_tac `m = LENGTH ws - 1 - i` >>
  `m <= LENGTH ws` by (qunabbrev_tac `m` >> decide_tac) >>
  `LENGTH (TAKE m ws) = m` by simp [LENGTH_TAKE] >>
  Cases_on `j + i + 1 < LENGTH ws` >-
    (`j < m` by (qunabbrev_tac `m` >> decide_tac) >>
     `j < LENGTH (TAKE m ws)` by decide_tac >>
     asm_simp_tac bool_ss [CL_Model_chain_lt] >>
     `LENGTH ws - 1 - (j + i + 1) = m - 1 - j` by
       (qunabbrev_tac `m` >> decide_tac) >>
     `m - 1 - j < m` by decide_tac >>
     `m - 1 - j < LENGTH ws` by decide_tac >>
     `m - 1 - j < LENGTH (TAKE m ws)` by decide_tac >>
     asm_simp_tac bool_ss [indframe_getD_EL, EL_TAKE]) >>
  `LENGTH ws <= j + i + 1` by decide_tac >>
  `m <= j` by (qunabbrev_tac `m` >> decide_tac) >>
  `LENGTH (TAKE m ws) <= j` by decide_tac >>
  asm_simp_tac bool_ss [CL_Model_chain_ge] >>
  AP_TERM_TAC >> qunabbrev_tac `m` >> decide_tac
QED

(* Lean: ConLeche.Model.chain_cons_eq_instE  Model_IndFrame.lean:90 *)
Theorem CL_Model_chain_cons_eq_instE:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (w:CL_Term_Term) (ws:CL_Term_Term list).
       CL_Model_chain L rho (w :: ws) =
         CL_Semantics_instE (LENGTH ws) (CL_Semantics_interp L rho w) (CL_Model_chain L rho ws))
Proof
  simp [FUN_EQ_THM, CL_Semantics_instE_def] >> rpt strip_tac >>
  rename1 `CL_Model_chain L rho (w::ws) i = _` >>
  Cases_on `i < LENGTH ws` >-
    (`i < LENGTH (w::ws)` by (simp [] >> decide_tac) >>
     `LENGTH (w::ws) - 1 - i = SUC (LENGTH ws - 1 - i)` by (simp [] >> decide_tac) >>
     asm_simp_tac (bool_ss) [CL_Model_chain_lt] >>
     simp [CL_List_getD_def, oEL_def]) >>
  Cases_on `i = LENGTH ws` >-
    (`i < LENGTH (w::ws)` by simp [] >>
     `LENGTH (w::ws) - 1 - i = 0` by simp [] >>
     asm_simp_tac bool_ss [CL_Model_chain_lt] >>
     simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  `LENGTH (w::ws) <= i` by (simp [] >> decide_tac) >>
  `LENGTH ws <= i - 1` by decide_tac >>
  asm_simp_tac bool_ss [CL_Model_chain_ge] >>
  AP_TERM_TAC >> simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.interp_instSeq  Model_IndFrame.lean:125 *)
Theorem CL_Model_interp_instSeq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ws:CL_Term_Term list) (e:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Term_Term_instSeq ws (LENGTH ws - 1) e) =
         CL_Semantics_interp L (CL_Model_chain L rho ws) e)
Proof
  gen_tac >> strip_tac >> Induct_on `ws` >-
    simp [CL_Term_Term_instSeq_def, CL_Model_chain_def, CL_Model_consN_def] >>
  simp [CL_Term_Term_instSeq_def] >> rpt gen_tac >>
  simp [CL_Semantics_interp_inst] >>
  `CL_Semantics_shiftE (LENGTH ws) 0 (CL_Model_chain L rho ws) = rho` by
    (simp [FUN_EQ_THM, CL_Semantics_shiftE_def] >> gen_tac >>
     `LENGTH ws <= i + LENGTH ws` by decide_tac >>
     simp [CL_Model_chain_ge]) >>
  simp [GSYM CL_Model_chain_cons_eq_instE]
QED

(* Lean: ConLeche.Model.ctxInstAtAV  Model_IndFrame.lean:155 *)
Definition CL_Model_ctxInstAtAV_def:
  (CL_Model_ctxInstAtAV : CL_Term_Term -> num -> CL_Term_Term list -> CL_Term_Term list) (v:CL_Term_Term)
    (j:num)
    [] =
    [] /\
  (CL_Model_ctxInstAtAV : CL_Term_Term -> num -> CL_Term_Term list -> CL_Term_Term list) (v:CL_Term_Term)
    (j:num)
    ((B:CL_Term_Term) :: (Gamma:CL_Term_Term list)) =
    CL_Term_Term_inst B v (j + LENGTH Gamma) :: CL_Model_ctxInstAtAV v j Gamma
End

(* Lean: ConLeche.Model.ctxInstAtAV_cons  Model_IndFrame.lean:166 *)
Theorem CL_Model_ctxInstAtAV_cons:
  !(v:CL_Term_Term) (j:num) (B:CL_Term_Term) (Gamma:CL_Term_Term list).
    CL_Model_ctxInstAtAV v j (B :: Gamma) =
      CL_Term_Term_inst B v (j + LENGTH Gamma) :: CL_Model_ctxInstAtAV v j Gamma
Proof
  simp [CL_Model_ctxInstAtAV_def]
QED

(* Lean: ConLeche.Model.ctxInstAtAV_append  Model_IndFrame.lean:171 *)
Theorem CL_Model_ctxInstAtAV_append:
  !(v:CL_Term_Term) (j:num) (Gamma1:CL_Term_Term list) (Gamma2:CL_Term_Term list).
    CL_Model_ctxInstAtAV v j (Gamma1 ++ Gamma2) =
      CL_Model_ctxInstAtAV v (j + LENGTH Gamma2) Gamma1 ++ CL_Model_ctxInstAtAV v j Gamma2
Proof
  gen_tac >> gen_tac >> Induct_on `Gamma1` >>
  simp [CL_Model_ctxInstAtAV_def, AC ADD_COMM ADD_ASSOC]
QED

(* Lean: ConLeche.Model.ctxInstAtAV_snoc  Model_IndFrame.lean:181 *)
Theorem CL_Model_ctxInstAtAV_snoc:
  !(v:CL_Term_Term) (j:num) (Gamma:CL_Term_Term list) (A:CL_Term_Term).
    CL_Model_ctxInstAtAV v j (Gamma ++ [A]) =
      CL_Model_ctxInstAtAV v (j + 1) Gamma ++ [CL_Term_Term_inst A v j]
Proof
  simp [CL_Model_ctxInstAtAV_append, CL_Model_ctxInstAtAV_def]
QED

Theorem indframe_getD_cons[local]:
  (!x xs d. CL_List_getD (x::xs) 0 d = x) /\
  (!x xs n d. CL_List_getD (x::xs) (SUC n) d = CL_List_getD xs n d)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.ctxInstAtAV_getD  Model_IndFrame.lean:187 *)
Theorem CL_Model_ctxInstAtAV_getD:
  !(v:CL_Term_Term) (j:num) (Gamma:CL_Term_Term list) (i:num).
    i < LENGTH Gamma ==>
    CL_List_getD (CL_Model_ctxInstAtAV v j Gamma) i CL_Term_instInhabitedTerm =
      CL_Term_Term_inst (CL_List_getD Gamma i CL_Term_instInhabitedTerm) v (j + LENGTH Gamma - 1 - i)
Proof
  gen_tac >> gen_tac >> Induct_on `Gamma` >> simp [] >>
  gen_tac >> Cases_on `i` >>
  simp [CL_Model_ctxInstAtAV_def, indframe_getD_cons] >>
  rpt strip_tac >> asm_simp_tac bool_ss [] >> AP_TERM_TAC >> decide_tac
QED

(* Lean: ConLeche.Model.PiTeleAV.inst  Model_IndFrame.lean:204 *)
Theorem CL_Model_PiTeleAV_inst:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV k TT Gamma R ==>
    (!(v:CL_Term_Term) (j:num).
       CL_Model_PiTeleAV k (CL_Term_Term_inst TT v j) (CL_Model_ctxInstAtAV v j Gamma)
         (CL_Term_Term_inst R v (j + k)))
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >>
  simp [CL_Model_ctxInstAtAV_def, CL_Model_PiTeleAV_nil] >>
  rpt strip_tac >> simp [CL_Term_Term_inst_pi, CL_Model_ctxInstAtAV_snoc] >>
  irule CL_Model_PiTeleAV_cons >>
  once_rewrite_tac [numLib.DECIDE ``!j k:num. j + (k + 1) = j + 1 + k``] >>
  first_assum (ACCEPT_TAC o Q.SPECL [`v`, `j + 1`])
QED

Theorem indframe_PiTeleAV_length[local]:
  !k TT Gamma R. CL_Model_PiTeleAV k TT Gamma R ==> LENGTH Gamma = k
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> simp []
QED

(* Lean: ConLeche.Model.sat_of_tower  Model_IndFrame.lean:225 *)
Theorem CL_Model_sat_of_tower:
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
          CL_Semantics_Sat L Gamma (CL_Model_chain L rho ws)))
Proof
  rpt strip_tac >>
  `LENGTH Gamma = k` by metis_tac [indframe_PiTeleAV_length] >>
  simp_tac bool_ss [CL_Semantics_Sat_def] >> rpt strip_tac >>
  `i < k` by fs [oEL_EQ_EL] >>
  `i < LENGTH ws` by decide_tac >>
  `k - 1 - i < k` by decide_tac >>
  `k - 1 - (k - 1 - i) = i` by decide_tac >>
  `CL_List_getD Gamma i CL_Term_instInhabitedTerm = Aa` by
    simp [CL_List_getD_def, CL_Option_getD_def] >>
  qpat_x_assum `!n. _` (qspec_then `k - 1 - i` mp_tac) >>
  asm_simp_tac bool_ss [CL_Model_chain_lt, CL_Model_chain_tail]
QED
