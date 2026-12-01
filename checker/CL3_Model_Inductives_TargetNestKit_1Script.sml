Theory CL3_Model_Inductives_TargetNestKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Core CLT_Term_Syntax CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1
  CLT_SetTheory_Derive_Graphs CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2 CL3_SetModel_NestRec_3
  CL3_SetModel_NestRec_4 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpSClause  Model_Inductives_TargetNestKit.lean:46 *)
Definition CL_Model_lfpSClause_def:
  (CL_Model_lfpSClause : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> (num -> 'V,'V) CL_SetTheory_SClause)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (Is:num -> 'V) =
    (<| w := D.w psi;
        N := D.N;
        Is := Is;
        Phi := D.Phi psi;
        Fits := (\(rhop:num -> 'V) (X:num -> 'V) (t:'V) (c:num) (j:num) (fs:'V list).
                   CL_Model_LfpDatum_HFits L D psi rhop X t c j fs);
        inj := D.inj psi |> : (num -> 'V,'V) CL_SetTheory_SClause)
End

(* Lean: ConLeche.Model.lfpSClause_carrier  Model_Inductives_TargetNestKit.lean:60 *)
Theorem CL_Model_lfpSClause_carrier:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (Is:num -> 'V) (rhop:num -> 'V).
       CL_Model_LfpDatum_idx L D psi rhop = Is ==>
       CL_SetTheory_SClause_carrier L (CL_Model_lfpSClause L D psi Is) rhop = CL_Model_LfpDatum_carrier L D psi rhop)
Proof
  simp [CL_SetTheory_SClause_carrier_def, CL_Model_lfpSClause_def,
        CL_Model_LfpDatum_carrier_def]
QED

(* Lean: ConLeche.Model.lfpSClause_okAt  Model_Inductives_TargetNestKit.lean:66 *)
Theorem CL_Model_lfpSClause_okAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num)
      (Is:num -> 'V) (rhop:num -> 'V).
       CL_Model_LfpClause L acval D ==>
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       (!(c:num). c < D.N ==> CL_Model_LfpDatum_idx L D psi rhop c = Is c) ==>
       CL_SetTheory_SClause_OkAt L (CL_Model_lfpSClause L D psi Is) rhop)
Proof
  rpt strip_tac
  >> ‘!X. CL_SetTheory_InTupleSpace L (D.w psi) D.N Is X <=>
           CL_SetTheory_InTupleSpace L (D.w psi) D.N
             (CL_Model_LfpDatum_idx L D psi rhop) X’
     by (rw [CL_SetTheory_InTupleSpace_def] >> metis_tac [])
  >> ‘!X Y. CL_SetTheory_TupleLe L D.N Is X Y <=>
             CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi rhop) X Y’
     by (rw [CL_SetTheory_TupleLe_def] >> metis_tac [])
  >> simp [CL_SetTheory_SClause_OkAt_def, CL_Model_lfpSClause_def,
           CL_SetTheory_MonoTuple_def, CL_SetTheory_MapsTuple_def,
           CL_SetTheory_IsClosedTuple_def]
  >> rpt conj_tac
  >- metis_tac [CL_Model_LfpClause_mono, CL_SetTheory_MonoTuple_def]
  >- fs [CL_Model_LfpClause_def, CL_SetTheory_MapsTuple_def]
  >- metis_tac [CL_Model_LfpClause_closed, CL_SetTheory_IsClosedTuple_def]
  >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac
  >> ‘CL_Model_LfpDatum_idx L D psi rhop c = Is c’ by metis_tac []
  >> pop_assum (fn th => REWRITE_TAC [GSYM th])
  >> metis_tac [CL_Model_LfpClause_fibre_holes]
QED

(* Lean: ConLeche.Model.pinIdx  Model_Inductives_TargetNestKit.lean:91 *)
Definition CL_Model_pinIdx_def:
  (CL_Model_pinIdx : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> bool -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (fr:num -> 'V)
    (live:bool)
    (c:num) =
    if live then CL_Model_LfpDatum_idx L D psi fr c else CL_SetTheory_empty L
End

(* Lean: ConLeche.Model.pinIdx_of  Model_Inductives_TargetNestKit.lean:98 *)
Theorem CL_Model_pinIdx_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (fr:num -> 'V) (live:bool).
       live ==> CL_Model_pinIdx L D psi fr live = CL_Model_LfpDatum_idx L D psi fr)
Proof
  simp [FUN_EQ_THM, CL_Model_pinIdx_def]
QED

(* Lean: ConLeche.Model.live_of_mem_pinIdx  Model_Inductives_TargetNestKit.lean:102 *)
Theorem CL_Model_live_of_mem_pinIdx:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (fr:num -> 'V) (live:bool) (c:num) (t:'V).
       L.Mem t (CL_Model_pinIdx L D psi fr live c) ==> live)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac
  >> Cases_on ‘live’ >> simp [CL_Model_pinIdx_def, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.Model.lfpNestKit  Model_Inductives_TargetNestKit.lean:109 *)
(* Encoding note: the nested kit's data are the tuple (nC, cl, fr, dp, D, Adm, pred); the proof arguments hD, hcl, hAdm, trans, calls, top and `acval` of the Lean def only feed the erased proof fields of NestKit, so they have no HOL argument *)
Definition CL_Model_lfpNestKit_def:
  (CL_Model_lfpNestKit : 'V CL_SetTheory_ops -> num -> (num -> 'V CL_Model_LfpDatum) -> (num -> CL_Name -> num) -> (num -> num -> 'V) -> (num -> bool) -> (num -> num) -> num -> (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) -> ('V CL_SetTheory_NDec -> 'V) -> num # (num -> (num -> 'V,'V) CL_SetTheory_SClause) # (num -> num -> 'V) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # ('V CL_SetTheory_NDec -> 'V))
    (L:'V CL_SetTheory_ops)
    (nC:num)
    (Db:num -> 'V CL_Model_LfpDatum)
    (psib:num -> CL_Name -> num)
    (frb:num -> num -> 'V)
    (live:num -> bool)
    (dp:num -> num)
    (Dd:num)
    (Adm:num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool)
    (pred:'V CL_SetTheory_NDec -> 'V) =
    (nC,
     (\(b:num). CL_Model_lfpSClause L (Db b) (psib b) (CL_Model_pinIdx L (Db b) (psib b) (frb b) (live b))),
     frb,
     dp,
     Dd,
     Adm,
     pred)
End
