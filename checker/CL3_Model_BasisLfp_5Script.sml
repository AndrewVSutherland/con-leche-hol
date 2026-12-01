Theory CL3_Model_BasisLfp_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_1 CLT_Term_Syntax CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CLT_Kernel_Name
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_SetTheory_Core_1 CL3_Model_BasisLfp_1
  CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfp0_carrier  Model_BasisLfp.lean:102 *)
Theorem CL_Model_lfp0_carrier:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list) (psi:CL_Name -> num) (rhop:num -> 'V) (CC:'V).
       L.Mem CC (CL_SetTheory_strictU L (w psi)) ==>
       CL_SetTheory_Subset L (FF CC) CC ==>
       (!(SS:'V).
          L.Mem SS (CL_SetTheory_strictU L (w psi)) ==>
          CL_SetTheory_Subset L (FF SS) SS ==>
          CL_SetTheory_Subset L CC SS) ==>
       CL_SetTheory_app L (CL_Model_LfpDatum_carrier L (CL_Model_lfp0 L nm w FF inj n cn flds) psi rhop 0)
         (CL_SetTheory_pt L) =
         CC)
Proof
  rpt strip_tac >>
  qabbrev_tac `D = CL_Model_lfp0 L nm w FF inj n cn flds` >>
  qabbrev_tac `X0 = \m:num. CL_SetTheory_famOf L (\i. CC) (CL_SetTheory_unitSet L)` >>
  `D.w psi = w psi /\ D.N = 1` by simp [Abbr`D`, CL_Model_lfp0_def] >>
  `!m. CL_Model_LfpDatum_idx L D psi rhop m = CL_SetTheory_unitSet L`
    by simp [Abbr`D`, CL_Model_lfp0_idx] >>
  `!X m. CL_SetTheory_app L (D.Phi psi rhop X m) (CL_SetTheory_pt L) =
         FF (CL_SetTheory_app L (X 0) (CL_SetTheory_pt L))`
    by simp [Abbr`D`, CL_Model_app_lfp0_Phi] >>
  `L.Mem (CL_SetTheory_pt L) (CL_SetTheory_unitSet L)`
    by simp [CL_SetTheory_pt_mem_unitSet] >>
  `!m. CL_SetTheory_app L (X0 m) (CL_SetTheory_pt L) = CC`
    by simp [Abbr`X0`, CL_SetTheory_app_famOf] >>
  `CL_SetTheory_IsClosedTuple L (w psi) 1
      (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop) X0` by
    (simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_InTupleSpace_def,
           CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def,
           CL_SetTheory_mem_unitSet_iff] >>
     simp [Abbr`X0`, CL_SetTheory_famOf_mem_famSpace]) >>
  simp [CL_Model_LfpDatum_carrier_def] >>
  drule_then irule CL_SetTheory_Subset_antisymm >> conj_tac
  >- (drule_then (qspecl_then
         [`w psi`, `1`, `CL_Model_LfpDatum_idx L D psi rhop`, `D.Phi psi rhop`, `X0`]
         mp_tac) CL_SetTheory_lfpTuple_le >>
      simp [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def,
            CL_SetTheory_mem_unitSet_iff])
  >- (`L.Mem (CL_SetTheory_pt L) (CL_Model_LfpDatum_idx L D psi rhop 0)`
        by simp [] >>
      qpat_assum `CL_SetTheory L` (fn hL =>
        qpat_assum `CL_SetTheory_IsClosedTuple L (w psi) 1 _ _ X0` (fn hc =>
          qpat_assum `L.Mem (CL_SetTheory_pt L) (CL_Model_LfpDatum_idx L D psi rhop 0)` (fn hp =>
            qpat_assum `L.Mem CC (CL_SetTheory_strictU L (w psi))` (fn hu =>
              let
                val (ops, lev, arity, idx, phi, x0) =
                  case snd (strip_comb (concl hc)) of
                    [a,b,c,d,e,f] => (a,b,c,d,e,f)
                  | _ => raise Fail "expected a closed tuple"
                val th = SPECL [lev, arity, idx, phi]
                  (MP (ISPEC ops CL_SetTheory_subset_app_lfpTuple) hL)
                val hex = EXISTS (lhand (concl th), x0) hc
                val hm = MP (Q.SPEC `0` (MP th hex)) (DECIDE ``(0:num) < 1``)
                val hf = SPECL [lhand (concl hp), lhand (concl hu)] hm
              in irule (MP (MP hf hp) hu) end)))) >>
      simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_InTupleSpace_def,
            CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def,
            CL_SetTheory_mem_unitSet_iff] >>
      rpt strip_tac >> first_x_assum irule >> conj_tac >> fs [] >>
      irule CL_SetTheory_famSpace_app >> fs [] >>
      TRY (qexists_tac `CL_SetTheory_unitSet L`) >> fs [])
QED
