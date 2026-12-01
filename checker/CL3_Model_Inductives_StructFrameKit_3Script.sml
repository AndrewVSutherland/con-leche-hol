Theory CL3_Model_Inductives_StructFrameKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Kernel_ExprOps CLT_Model_Currency CLT_Verify_Denote
  CL_Model_OpenedCtx_1 CL_Model_Rules_RedSoundKit_2 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_TypeU
  CL3_Model_IndTele_1 CL3_Model_Claims_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtxOk.transfer  Model_Inductives_StructFrameKit.lean:549 *)
Theorem CL_Model_CtxOk_transfer:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (Delta1:CL_Term_Term list) (Delta2:CL_Term_Term list) (b:CL_Expr).
          CL_Model_CtxOk L env m phi d Delta1 b ==>
          LENGTH Delta2 = d ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L Delta2 rho ==> CL_Semantics_Sat L Delta1 rho) ==>
          (!(p:num) (A1:CL_Term_Term) (A2:CL_Term_Term).
             oEL p Delta1 = SOME A1 ==>
             oEL p Delta2 = SOME A2 ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L Delta2 rho ==>
                CL_Semantics_interp L (\(j:num). rho (j + p + 1)) A1 =
                  CL_Semantics_interp L (\(j:num). rho (j + p + 1)) A2)) ==>
          CL_Model_CtxOk L env m phi d Delta2 b))
Proof
  PURE_REWRITE_TAC [CL_Model_CtxOk_def] >> rpt strip_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  qpat_x_assum `!l. MEM l _ ==> _` (drule_then strip_assume_tac) >>
  TRY (first_assum ACCEPT_TAC) >>
  `d - 1 - FST l < LENGTH Delta2` by decide_tac >>
  qexistsl_tac [`tya`, `EL (d - 1 - FST l) Delta2`] >>
  `oEL (d - 1 - FST l) Delta2 = SOME (EL (d - 1 - FST l) Delta2)`
    by simp [oEL_THM] >>
  asm_rewrite_tac [] >> metis_tac []
QED

Triviality frameKit_piTele_length:
  !k TT Gamma R. CL_Model_PiTeleAV k TT Gamma R ==> LENGTH Gamma = k
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> simp []
QED

(* Lean: ConLeche.Model.piTeleAV_graded  Model_Inductives_StructFrameKit.lean:574 *)
Theorem CL_Model_piTeleAV_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(Delta0:CL_Term_Term list).
          (!(rho:num -> 'V). CL_Semantics_Sat L Delta0 rho ==> CL_Semantics_WellDenoted L rho TT) ==>
          (!(i:num).
             i < k ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L (DROP (k - i) Gamma ++ Delta0) rho ==>
                CL_Model_WellDenotedTy L rho (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm))) /\
          (!(rho:num -> 'V). CL_Semantics_Sat L (Gamma ++ Delta0) rho ==> CL_Semantics_WellDenoted L rho R)))
Proof
  gen_tac >> disch_tac >> ho_match_mp_tac CL_Model_PiTeleAV_strongind >>
  conj_tac >- simp [] >>
  rpt (gen_tac ORELSE (disch_then strip_assume_tac)) >>
  drule_then assume_tac frameKit_piTele_length >>
  `!rho. CL_Semantics_Sat L (A::Delta0) rho ==>
          CL_Semantics_WellDenoted L rho TT` by
    (rpt strip_tac >> drule_all CL_Model_Sat_cons_inv >> strip_tac >>
     qpat_x_assum `!r. CL_Semantics_Sat L Delta0 r ==> _`
       (qspec_then `\j. rho (j + 1)` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
     drule_all CL_Semantics_WellDenoted_pi_body >> simp [CL_Model_cons_eta]) >>
  qpat_x_assum `!D. (!r. CL_Semantics_Sat L D r ==> CL_Semantics_WellDenoted L r TT) ==> _`
    (qspec_then `A::Delta0` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac
  >- (gen_tac >> Cases_on `i` >> simp []
      >- (`DROP (k + 1) (Gamma ++ [A]) = []` by
            (irule DROP_LENGTH_TOO_LONG >> simp []) >>
          simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN, CL_Option_getD_def] >>
          rpt strip_tac >>
          qspecl_then [`L`, `rho`, `A`, `TT`] mp_tac CL_Semantics_WellDenoted_pi_dom >>
          asm_simp_tac bool_ss []) >>
      strip_tac >>
      `n < k` by decide_tac >>
      `k + 1 - SUC n = k - n` by decide_tac >>
      `k - SUC n = k - 1 - n` by decide_tac >>
      `k - n <= LENGTH Gamma` by decide_tac >>
      `DROP (k + 1 - SUC n) (Gamma ++ [A]) = DROP (k - n) Gamma ++ [A]` by
        (PURE_ASM_REWRITE_TAC [] >> irule DROP_APPEND1 >> first_assum ACCEPT_TAC) >>
      `LENGTH (Gamma ++ [A]) = k + 1` by simp [] >>
      `k - 1 - n < k` by decide_tac >>
      `k - 1 - n < k + 1` by decide_tac >>
      `CL_List_getD (Gamma ++ [A]) (k - SUC n) CL_Term_instInhabitedTerm =
       CL_List_getD Gamma (k - 1 - n) CL_Term_instInhabitedTerm` by
        asm_rewrite_tac [CL_List_getD_def, oEL_THM, EL_APPEND_EQN] >>
      qpat_x_assum `!i. i < k ==> _` (qspec_then `n` mp_tac) >>
      asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  fs [Excl "APPEND_ASSOC", GSYM APPEND_ASSOC]
QED

(* Lean: ConLeche.Model.ClaimsAt  Model_Inductives_StructFrameKit.lean:643 *)
Definition CL_Model_ClaimsAt_def:
  CL_Model_ClaimsAt (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (FF:num) <=>
    CL_Model_WhnfClaim L env m phi FF /\
    CL_Model_DefEqClaim L env m phi FF /\
    CL_Model_InferClaim L env m phi FF /\
    CL_Model_InferReads L env m phi FF /\
    CL_Model_SortSemAt L env m phi FF
End
