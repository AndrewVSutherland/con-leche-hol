Theory CL3_Model_BasisLfp_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CL_SetTheory_Derive_Pt_1 CLT_Term_Syntax CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Sat_1 CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core
  CLT_Semantics_Sat CLT_SetTheory_Derive_Tg CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
  CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem lfp0_projections[local]:
  !L nm w FF inj n cn flds psi c j fs.
    (CL_Model_lfp0 L nm w FF inj n cn flds).k = 1 /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).N = 1 /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).w = w /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).params psi = [] /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).pars c psi = [] /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).ids c psi = [] /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).u c psi = 0 /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).nctors c = n /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).fields psi c j = flds j /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).inj psi c j fs = inj j fs /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).ctorName c j = cn j /\
    (CL_Model_lfp0 L nm w FF inj n cn flds).resIdx psi c j = [] /\
    CL_Model_LfpDatum_member (CL_Model_lfp0 L nm w FF inj n cn flds) 0 = nm
Proof
  simp [CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem lfp0_empty_spine[local]:
  CL_Semantics_SpineFit L rho [] xs <=> xs = []
Proof
  Cases_on `xs` >> simp [CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Model.lfp0_clause  Model_BasisLfp.lean:131 *)
Theorem CL_Model_lfp0_clause:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (fits:'V -> num -> 'V list -> bool) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (CC:(CL_Name -> num) -> 'V).
       (!(psi:CL_Name -> num) (SS:'V).
          L.Mem SS (CL_SetTheory_strictU L (w psi)) ==> L.Mem (FF SS) (CL_SetTheory_strictU L (w psi))) ==>
       (!(SS:'V) (x:'V). L.Mem x (FF SS) <=> (?(j:num) (fs:'V list). fits SS j fs /\ x = inj j fs)) ==>
       (!(psi:CL_Name -> num). L.Mem (CC psi) (CL_SetTheory_strictU L (w psi))) ==>
       (!(psi:CL_Name -> num). CL_SetTheory_Subset L (FF (CC psi)) (CC psi)) ==>
       (!(psi:CL_Name -> num) (SS:'V).
          L.Mem SS (CL_SetTheory_strictU L (w psi)) ==>
          CL_SetTheory_Subset L (FF SS) SS ==>
          CL_SetTheory_Subset L (CC psi) SS) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_interp L rho (acval nm psi) = CC psi) ==>
       (!(rhop:num -> 'V) (SS:'V) (j:num) (fs:'V list).
          fits SS j fs <=> j < n /\ CL_Semantics_SpineFit L (CL_Semantics_cons SS rhop) (flds j) fs) ==>
       (!(psi:CL_Name -> num). w psi = 0 ==> (!(j:num) (fs:'V list). inj j fs = CL_SetTheory_pt L)) ==>
       (!(psi:CL_Name -> num).
          w psi <> 0 ==>
          (!(j:num) (fs:'V list) (j':num) (fs':'V list).
             j < n ==>
             j' < n ==>
             LENGTH fs = LENGTH (flds j) ==>
             LENGTH fs' = LENGTH (flds j') ==>
             inj j fs = inj j' fs' ==>
             j = j' /\ fs = fs')) ==>
       (!(psi:CL_Name -> num). w psi <> 0 ==> (!(j:num) (fs:'V list). inj j fs <> CL_SetTheory_pt L)) ==>
       (!(j:num).
          j < n ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (fs:'V list).
             CL_Semantics_SpineFit L (CL_Semantics_cons (CC psi) rho) (flds j) fs ==>
             FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (acval (cn j) psi)) fs = inj j fs)) ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V) (SS:'V).
          w psi <> 0 ==>
          L.Mem SS (CL_SetTheory_univ L (w psi)) ==>
          (!(j:num). j < n ==> CL_Semantics_FieldsOkB L (w psi) (CL_Semantics_cons SS rhop) (flds j))) ==>
       (!(psi:CL_Name -> num).
          ?(A:'V).
            (w psi <> 0 ==> L.Mem A (CL_SetTheory_tg L (w psi))) /\
            (!(SS:'V) (j:num) (fs:'V list).
               fits SS j fs ==>
               (?(B:'V) (g:'V -> 'V).
                  CL_SetTheory_Subset L B A /\
                  (!(b:'V). L.Mem b B ==> L.Mem (g b) SS) /\
                  (!(S':'V). (!(b:'V). L.Mem b B ==> L.Mem (g b) S') ==> fits S' j fs)))) ==>
       CL_Model_LfpClause L acval (CL_Model_lfp0 L nm w FF inj n cn flds))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  `!psi rhop. CL_Model_LfpDatum_idx L (CL_Model_lfp0 L nm w FF inj n cn flds) psi rhop =
        (\c. CL_SetTheory_unitSet L)` by
    simp [FUN_EQ_THM, CL_Model_lfp0_idx] >>
  `!psi rhop. CL_SetTheory_app L
        (CL_Model_LfpDatum_carrier L (CL_Model_lfp0 L nm w FF inj n cn flds) psi rhop 0)
        (CL_SetTheory_pt L) = CC psi` by
    (rpt gen_tac >> irule CL_Model_lfp0_carrier >> simp []) >>
  qpat_assum `CL_SetTheory L` (fn hL =>
  qpat_assum `!psi rhop. CL_Model_LfpDatum_idx L _ psi rhop = _` (fn hidx =>
  qpat_assum `!psi rhop. CL_SetTheory_app L (CL_Model_LfpDatum_carrier L _ psi rhop 0) _ = _` (fn hcarrier =>
  qpat_assum `!psi rho. CL_Semantics_interp L rho (acval nm psi) = CC psi` (fn hleaf =>
  qpat_assum `!rhop SS j fs. fits SS j fs <=> _` (fn hholes =>
  let
    val lt1 = numLib.DECIDE ``!c:num. c < 1 <=> c = 0``
    val pt_mem = MATCH_MP CL_SetTheory_pt_mem_unitSet hL
    val hf = [hL, CL_Model_LfpDatum_HFits_def, lfp0_projections,
              CL_Model_lfp0_frame]
    fun norm ths = simp_tac (srw_ss ()) ths
  in
    norm [hL,hidx,hcarrier,hleaf,CL_Model_LfpClause_def,lfp0_projections,
          CL_Semantics_IdxOk_def, CL_Semantics_FieldsOkB_def,
          CL_Semantics_FieldsBound_def, CL_Semantics_Sat_nil,
          CL_Model_LfpResIdxFit_def, lfp0_empty_spine, CL_Semantics_tupW_def,
          CL_Semantics_consList_def, lt1] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (norm [CL_SetTheory_MapsTuple_def, CL_SetTheory_InTupleSpace_def,
              CL_Model_lfp0_def, lt1] >>
        rpt strip_tac >>
        irule (MATCH_MP CL_SetTheory_famOf_mem_famSpace hL) >>
        rpt strip_tac >>
        BETA_TAC >>
        qpat_assum `!psi SS. _ ==> L.Mem (FF SS) _` (fn hm => irule hm) >>
        irule (MATCH_MP CL_SetTheory_famSpace_app hL) >>
        qexists_tac `CL_SetTheory_unitSet L` >> simp [pt_mem])
    >- (rpt gen_tac >>
        qpat_x_assum `!psi. ?A. _` (qspec_then `psi` strip_assume_tac) >>
        qexists_tac `A` >> conj_tac >- first_assum ACCEPT_TAC >>
        norm (hidx :: lt1 :: CL_Model_LfpDatum_FitAcc_def :: hf) >>
        norm [GSYM (Q.SPEC `rhop` hholes)] >>
        rpt strip_tac >>
        qpat_x_assum `!SS j fs. _ ==> ?B g. _` drule >>
        disch_then (qx_choose_then `B` (qx_choose_then `g` strip_assume_tac)) >>
        qexistsl_tac [`B`, `\b. (0,CL_SetTheory_pt L,g b)`] >>
        norm [CL_SetTheory_InTup_def, pt_mem] >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        rpt gen_tac >> rpt disch_tac >>
        qpat_assum `!S'. _ ==> fits S' j fs` (fn hs =>
        qpat_assum `!b. L.Mem b B ==> L.Mem (g b) (CL_SetTheory_app L (X' 0) (CL_SetTheory_pt L))`
          (fn hm =>
            let
              val fit' = MATCH_MP hs hm
              val info = EQ_MP (Q.SPECL [`rhop`, `CL_SetTheory_app L (X' 0) (CL_SetTheory_pt L)`,
                                        `j`, `fs`] hholes) fit'
            in norm (fit' :: CONJUNCTS info) end)))
    >- (norm [hL, CL_SetTheory_mem_unitSet_iff] >> rpt strip_tac >>
        qpat_assum `!SS x. _ <=> ?j fs. fits SS j fs /\ x = inj j fs` (fn hfib =>
          norm (CL_Model_app_lfp0_Phi :: hfib :: hf)) >>
        ntac 2 (AP_TERM_TAC >> ABS_TAC) >>
        AP_THM_TAC >> AP_TERM_TAC >>
        ACCEPT_TAC (Q.SPECL [`rhop`, `CL_SetTheory_app L (X 0) (CL_SetTheory_pt L)`,
                             `j`, `fs`] hholes))
    >- (norm (hcarrier :: hf) >> rpt strip_tac >>
        qpat_assum `!j. j < n ==> !psi rho fs. _` (fn hc =>
          irule (UNDISCH (Q.SPEC `j` hc))) >>
        first_assum ACCEPT_TAC)
    >- (norm [hL, CL_Model_lfp0_frame, CL_SetTheory_InTupleSpace_def, lt1] >>
        rpt strip_tac >> first_x_assum irule >> simp [] >>
        irule (MATCH_MP CL_SetTheory_famSpace_app_univ hL) >>
        qexists_tac `CL_SetTheory_unitSet L` >> simp [pt_mem])
  end)))))
QED
