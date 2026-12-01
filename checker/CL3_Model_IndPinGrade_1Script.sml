Theory CL3_Model_IndPinGrade_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Semantics_Interp_1 CLT_SetTheory_Core
  CLT_SetTheory_Derive_Pt CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Term_Subst
  CLT_Model_Env_Laws CLT_Semantics_Sat CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT_Verify_Denote_VClosed CLT_Kernel_Env CLT_Verify_Shift CLT_Verify_Denote
  CL3_Semantics_Interp_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Verify_Denote_TeleOpen_1
  CL3_SetTheory_Basic_1 CL3_Model_IndTele_1 CL3_Model_IndStageKit_1 CL3_Model_IndOpenRev_1
  CL3_Model_IndOpenRev_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.padA  Model_IndPinGrade.lean:76 *)
Definition CL_Model_padA_def:
  (CL_Model_padA : CL_Term_Term) = CL_Term_Term_eqE (CL_Term_Term_sort 0) (CL_Term_Term_sort 0)
End

(* Lean: ConLeche.Model.interp_padA  Model_IndPinGrade.lean:79 *)
Theorem CL_Model_interp_padA:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V).
       CL_Semantics_interp L rho CL_Model_padA =
         CL_SetTheory_eqv L (CL_SetTheory_univ L 0) (CL_SetTheory_univ L 0))
Proof
  simp [CL_Model_padA_def, CL_Semantics_interp_eqE, CL_Semantics_interp_sort]
QED

(* Lean: ConLeche.Model.wellDenoted_padA  Model_IndPinGrade.lean:83 *)
Theorem CL_Model_wellDenoted_padA:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho CL_Model_padA)
Proof
  simp [CL_Model_padA_def, CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Model.shiftE_chain  Model_IndPinGrade.lean:89 *)
Theorem CL_Model_shiftE_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list).
       CL_Semantics_shiftE (LENGTH ws) 0 (CL_Model_chain L rho ws) = rho)
Proof
  rpt strip_tac >> rw [FUN_EQ_THM, CL_Semantics_shiftE_def] >>
  simp [CL_Model_chain_ge]
QED

(* Lean: ConLeche.Model.wellDenoted_instSeq  Model_IndPinGrade.lean:100 *)
Theorem CL_Model_wellDenoted_instSeq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list) (X:CL_Term_Term).
       (!(w:CL_Term_Term). MEM w ws ==> CL_Semantics_WellDenoted L rho w) ==>
       CL_Semantics_WellDenoted L (CL_Model_chain L rho ws) X ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_instSeq ws (LENGTH ws - 1) X))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `ws`
  >- simp [CL_Model_chain_def, CL_Model_consN_def, CL_Term_Term_instSeq_def] >>
  rw [CL_Term_Term_instSeq_def] >>
  qpat_x_assum `!X. _ ==> _ ==> _` irule >>
  conj_tac
  >~ [`CL_Semantics_WellDenoted L (CL_Model_chain L rho ws) (CL_Term_Term_inst _ _ _)`]
  >- (`CL_Semantics_shiftE (LENGTH ws) 0 (CL_Model_chain L rho ws) = rho` by
        simp [CL_Model_shiftE_chain] >>
      `CL_Semantics_instE (LENGTH ws) (CL_Semantics_interp L rho h)
         (CL_Model_chain L rho ws) = CL_Model_chain L rho (h::ws)` by
        simp [CL_Model_chain_cons_eq_instE] >>
      `CL_Semantics_WellDenoted L rho h` by metis_tac [] >>
      mp_tac (Q.SPECL [`X`, `h`, `LENGTH (ws:CL_Term_Term list)`, `CL_Model_chain L rho ws`]
                (ISPEC ``(L:'V CL_SetTheory_ops)`` CL_Semantics_WellDenoted_inst)) >>
      simp []) >>
  metis_tac []
QED

Theorem pinGrade_chain_append_offset:
  !(L:'V CL_SetTheory_ops) rho zs ps i. CL_SetTheory L ==>
    CL_Model_chain L rho (zs ++ ps) (i + LENGTH ps) = CL_Model_chain L rho zs i
Proof
  rpt strip_tac >> Cases_on `i < LENGTH zs`
  >- (`i + LENGTH ps < LENGTH (zs ++ ps)` by (simp [] >> decide_tac) >>
      `LENGTH zs + LENGTH ps - 1 - (i + LENGTH ps) = LENGTH zs - 1 - i`
        by decide_tac >>
      `LENGTH zs - 1 - i < LENGTH zs` by decide_tac >>
      simp [CL_Model_chain_lt, CLT_PreludeTheory.CL_List_getD_def,
            oEL_THM, EL_APPEND_EQN]) >>
  `LENGTH zs <= i` by decide_tac >>
  `LENGTH (zs ++ ps) <= i + LENGTH ps` by (simp [] >> decide_tac) >>
  `i + LENGTH ps - (LENGTH zs + LENGTH ps) = i - LENGTH zs` by decide_tac >>
  simp [CL_Model_chain_ge]
QED

(* Lean: ConLeche.Model.sat_padded_chain  Model_IndPinGrade.lean:132 *)
Theorem CL_Model_sat_padded_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rP:num) (cnF:num) (TVa:CL_Term_Term) (RP:CL_Term_Term) (GammaP:CL_Term_Term list).
       CL_Model_PiTeleAV rP TVa GammaP RP ==>
       (!(zs:CL_Term_Term list) (rho:num -> 'V) (restR:CL_Term_Term).
          LENGTH zs = rP ==>
          CL_Model_TeleFitPA L rho TVa zs restR ==>
          CL_Semantics_Sat L (REPLICATE cnF (CL_Term_Term_sort 0) ++ GammaP)
            (CL_Model_chain L rho (zs ++ REPLICATE cnF CL_Model_padA))))
Proof
  rpt strip_tac >>
  `CL_Semantics_Sat L GammaP (CL_Model_chain L rho zs)` by
    (qpat_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`rP`, `TVa`, `GammaP`, `RP`]
         (MATCH_MP CL_Model_sat_of_tower h))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`zs`, `rho`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then irule >>
     qpat_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`rP`, `TVa`, `GammaP`, `RP`]
         (MATCH_MP CL_Model_teleFitPA_to_chain h))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`zs`, `rho`, `restR`] mp_tac) >>
     metis_tac []) >>
  fs [CL_Semantics_Sat_def] >> rpt strip_tac >>
  Cases_on `i < cnF`
  >- (`Aa = CL_Term_Term_sort 0` by
        fs [oEL_EQ_EL, EL_APPEND_EQN, EL_REPLICATE] >>
      `i < LENGTH (zs ++ REPLICATE cnF CL_Model_padA)` by
        (simp [] >> decide_tac) >>
      `LENGTH zs <= LENGTH zs + cnF - 1 - i` by decide_tac >>
      `LENGTH zs + cnF - 1 - i - LENGTH zs < cnF` by decide_tac >>
      `LENGTH zs + cnF - 1 - i < LENGTH zs + cnF` by decide_tac >>
      simp [CL_Model_chain_lt, CLT_PreludeTheory.CL_List_getD_def,
            CLT_PreludeTheory.CL_Option_getD_def, oEL_THM, EL_APPEND_EQN,
            EL_REPLICATE, CL_Semantics_interp_sort, CL_Model_interp_padA,
            CL_SetTheory_eqv_mem_univ]) >>
  `oEL (i - cnF) GammaP = SOME Aa` by
    (fs [oEL_EQ_EL, EL_APPEND_EQN] >> decide_tac) >>
  `CL_Model_chain L rho (zs ++ REPLICATE cnF CL_Model_padA) i =
     CL_Model_chain L rho zs (i - cnF)` by
    (mp_tac (Q.SPECL [`L`, `rho`, `zs`, `REPLICATE cnF CL_Model_padA`, `i - cnF`]
              pinGrade_chain_append_offset) >>
     `(i - cnF) + cnF = i` by decide_tac >> simp []) >>
  `(\j. CL_Model_chain L rho (zs ++ REPLICATE cnF CL_Model_padA) (i + (j + 1))) =
   (\j. CL_Model_chain L rho zs ((i - cnF) + (j + 1)))` by
    (rw [FUN_EQ_THM] >>
     mp_tac (Q.SPECL [`L`, `rho`, `zs`, `REPLICATE cnF CL_Model_padA`, `(i - cnF) + (j + 1)`]
               pinGrade_chain_append_offset) >>
     `(i - cnF) + (j + 1) + cnF = i + (j + 1)` by decide_tac >> simp []) >>
  qpat_assum `!i Aa. oEL i GammaP = SOME Aa ==> _`
    (qspecl_then [`i - cnF`, `Aa`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => asm_rewrite_tac [th])
QED

(* Lean: ConLeche.Model.nestedPinGrade  Model_IndPinGrade.lean:208 *)
Theorem CL_Model_nestedPinGrade:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
       (!(n:CL_Name) (psi:CL_Name -> num) (y:CL_Term_Term) (k:num).
          CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(rP:num) (cnF:num) (os:CL_Expr list).
          LENGTH os = rP ==>
          (!(i:num) (x:CL_Expr). oEL i os = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
          (!(x:CL_Expr). MEM x os ==> CL_Expr_WScoped (rP + cnF) x) ==>
          (!(x:CL_Expr). MEM x os ==> CL_Expr_looseBVarsBounded 0 x) ==>
          (!(p:CL_Expr).
             ~CL_Expr_hasFvar p ==>
             CL_Expr_looseBVarsBounded rP p ==>
             (!(vpa:CL_Term_Term).
                CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p) = SOME vpa ==>
                (!(TVa:CL_Term_Term) (RP:CL_Term_Term) (GammaP:CL_Term_Term list).
                   CL_Model_PiTeleAV rP TVa GammaP RP ==>
                   (!(w0:CL_Term_Term).
                      CL_Verify_denote acval env phi (rP + cnF) (CL_Expr_instSpine os (rP - 1) p) = SOME w0 ==>
                      (!(sigma:num -> 'V).
                         CL_Semantics_Sat L (REPLICATE cnF (CL_Term_Term_sort 0) ++ GammaP) sigma ==>
                         CL_Semantics_WellDenoted L sigma w0)) ==>
                   (!(rho:num -> 'V) (zs:CL_Term_Term list) (restR:CL_Term_Term).
                      LENGTH zs = rP ==>
                      (!(z:CL_Term_Term). MEM z zs ==> CL_Semantics_WellDenoted L rho z) ==>
                      CL_Model_TeleFitPA L rho TVa zs restR ==>
                      CL_Semantics_WellDenoted L rho (CL_Term_Term_instRevChain zs vpa)))))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`acval`, `env`, `phi`] CL_Model_pinCross) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`rP`, `cnF`, `CL_Model_padA`, `os`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `p` mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `vpa` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `zs` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`zs`, `rP`] mp_tac) >>
  simp [TAKE_LENGTH_ID_rwt, LENGTH_REPLICATE] >> strip_tac >>
  `LENGTH (zs ++ REPLICATE cnF CL_Model_padA) = rP + cnF` by simp [] >>
  qpat_x_assum `CL_Term_Term_instSeq _ _ _ = _` (SUBST1_TAC o SYM) >>
  `CL_Semantics_Sat L (REPLICATE cnF (CL_Term_Term_sort 0) ++ GammaP)
    (CL_Model_chain L rho (zs ++ REPLICATE cnF CL_Model_padA))` by
    (qpat_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`rP`, `cnF`, `TVa`, `RP`, `GammaP`]
         (MATCH_MP CL_Model_sat_padded_chain h))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`zs`, `rho`, `restR`] mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `CL_Semantics_WellDenoted L
      (CL_Model_chain L rho (zs ++ REPLICATE cnF CL_Model_padA)) w0` by
    (qpat_assum `!w0. CL_Verify_denote _ _ _ _ _ = SOME w0 ==> _`
       (qspec_then `w0` mp_tac) >>
     impl_tac >- simp [ADD_COMM] >>
     disch_then (qspec_then `CL_Model_chain (L:'V CL_SetTheory_ops) rho
       (zs ++ REPLICATE cnF CL_Model_padA)` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_wellDenoted_instSeq) >>
  disch_then (qspecl_then [`rho`, `zs ++ REPLICATE cnF CL_Model_padA`, `w0`] mp_tac) >>
  simp [MEM_APPEND, CL_Model_wellDenoted_padA, DISJ_IMP_THM, FORALL_AND_THM]
QED
