Theory CL3_SetModel_NestRec_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Graphs CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_NestRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.SClause.carrier  SetModel_NestRec.lean:114 *)
Definition CL_SetTheory_SClause_carrier_def:
  (CL_SetTheory_SClause_carrier : 'V CL_SetTheory_ops -> ('FF,'V) CL_SetTheory_SClause -> 'FF -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (C:('FF,'V) CL_SetTheory_SClause)
    (rho:'FF) =
    CL_SetTheory_lfpTuple L C.w C.N C.Is (C.Phi rho)
End

(* Lean: ConLeche.SetTheory.SClause.OkAt  SetModel_NestRec.lean:117 *)
Definition CL_SetTheory_SClause_OkAt_def:
  (CL_SetTheory_SClause_OkAt : 'V CL_SetTheory_ops -> ('FF,'V) CL_SetTheory_SClause -> 'FF -> bool)
    (L:'V CL_SetTheory_ops)
    (C:('FF,'V) CL_SetTheory_SClause)
    (rho:'FF) <=>
    CL_SetTheory_MonoTuple L C.w C.N C.Is (C.Phi rho) /\
    CL_SetTheory_MapsTuple L C.w C.N C.Is (C.Phi rho) /\
    (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L C.w C.N C.Is (C.Phi rho) L1) /\
    (!(X:num -> 'V).
       CL_SetTheory_InTupleSpace L C.w C.N C.Is X ==>
       (!(c:num).
          c < C.N ==>
          (!(t:'V).
             L.Mem t (C.Is c) ==>
             (!(x:'V).
                L.Mem x (CL_SetTheory_app L (C.Phi rho X c) t) <=>
                  (?(j:num) (fs:'V list). C.Fits rho X t c j fs /\ x = C.inj c j fs)))))
End

(* Lean: ConLeche.SetTheory.SClause.carrier_mem  SetModel_NestRec.lean:128 *)
Theorem CL_SetTheory_SClause_carrier_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(C:('FF,'V) CL_SetTheory_SClause) (rho:'FF).
       CL_SetTheory_InTupleSpace L C.w C.N C.Is (CL_SetTheory_SClause_carrier L C rho))
Proof
  simp [CL_SetTheory_SClause_carrier_def, CL_SetTheory_lfpTuple_mem]
QED

(* Lean: ConLeche.SetTheory.SClause.OkAt.inj_mem  SetModel_NestRec.lean:131 *)
Theorem CL_SetTheory_SClause_OkAt_inj_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(C:('FF,'V) CL_SetTheory_SClause) (rho:'FF).
       CL_SetTheory_SClause_OkAt L C rho ==>
       (!(c:num).
          c < C.N ==>
          (!(t:'V).
             L.Mem t (C.Is c) ==>
             (!(j:num) (fs:'V list).
                C.Fits rho (CL_SetTheory_SClause_carrier L C rho) t c j fs ==>
                L.Mem (C.inj c j fs) (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L C rho c) t)))))
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> simp [CL_SetTheory_SClause_OkAt_def] >> rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L C.w C.N C.Is (CL_SetTheory_SClause_carrier L C rho)`
    by metis_tac [CL_SetTheory_SClause_carrier_mem] >>
  `L.Mem (C.inj c j fs)
     (CL_SetTheory_app L (C.Phi rho (CL_SetTheory_SClause_carrier L C rho) c) t)`
    by metis_tac [] >>
  `CL_SetTheory_TupleLe L C.N C.Is (C.Phi rho (CL_SetTheory_SClause_carrier L C rho))
     (CL_SetTheory_SClause_carrier L C rho)` by
    (simp [CL_SetTheory_SClause_carrier_def] >>
     drule_then irule CL_SetTheory_lfpTuple_closed >> metis_tac []) >>
  fs [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.SClause.OkAt.ind  SetModel_NestRec.lean:139 *)
Theorem CL_SetTheory_SClause_OkAt_ind:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(C:('FF,'V) CL_SetTheory_SClause) (rho:'FF).
       CL_SetTheory_SClause_OkAt L C rho ==>
       (!(Q:num -> 'V -> 'V -> bool).
          (!(c:num).
             c < C.N ==>
             (!(t:'V).
                L.Mem t (C.Is c) ==>
                (!(j:num) (fs:'V list).
                   C.Fits rho (CL_SetTheory_sepTuple L C.w C.N C.Is (C.Phi rho) Q) t c j fs ==>
                   Q c t (C.inj c j fs)))) ==>
          (!(c:num).
             c < C.N ==>
             (!(t:'V).
                L.Mem t (C.Is c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (CL_SetTheory_SClause_carrier L C rho c) t) ==> Q c t x)))))
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> simp [CL_SetTheory_SClause_OkAt_def, CL_SetTheory_SClause_carrier_def] >>
  rpt strip_tac >>
  first_assum (fn th =>
    qspecl_then [`C.w`, `C.N`, `C.Is`, `C.Phi rho`] mp_tac
      (MATCH_MP CL_SetTheory_lfpTuple_induction th)) >>
  impl_tac >- metis_tac [] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `Q` mp_tac) >>
  impl_tac >- (
    `CL_SetTheory_InTupleSpace L C.w C.N C.Is (CL_SetTheory_sepTuple L C.w C.N C.Is (C.Phi rho) Q)`
      by simp [CL_SetTheory_sepTuple_mem] >>
    rpt strip_tac >> metis_tac []
  ) >>
  metis_tac []
QED
