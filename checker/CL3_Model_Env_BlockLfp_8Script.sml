Theory CL3_Model_Env_BlockLfp_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_SetModel_TupleTower
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpResIdxFit  Model_Env_BlockLfp.lean:381 *)
Definition CL_Model_LfpResIdxFit_def:
  (CL_Model_LfpResIdxFit : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> bool) (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum) <=>
    !(psi:CL_Name -> num) (rhop:num -> 'V).
      CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
      (!(c:num).
         c < D.N ==>
         (!(j:num).
            j < D.nctors c ==>
            (!(fs:'V list).
               CL_Semantics_SpineFit L
                 (CL_Model_LfpDatum_frame L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop))
                 (D.fields psi c j)
                 fs ==>
               CL_Semantics_SpineFit L rhop (D.ids c psi)
                 (MAP
                    (CL_Semantics_interp L
                       (CL_Semantics_consList fs
                          (CL_Model_LfpDatum_frame L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop))))
                    (D.resIdx psi c j)))))
End

(* Lean: ConLeche.Model.LfpClause  Model_Env_BlockLfp.lean:394 *)
Definition CL_Model_LfpClause_def:
  CL_Model_LfpClause (L:'V CL_SetTheory_ops) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (D:'V CL_Model_LfpDatum) <=>
    D.k <= D.N /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       (!(c:num). c < D.N ==> CL_Semantics_IdxOk L (D.u c psi) rhop (D.ids c psi))) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       CL_SetTheory_MapsTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       (?(A:'V).
          (D.w psi <> 0 ==> L.Mem A (CL_SetTheory_tg L (D.w psi))) /\
          CL_Model_LfpDatum_FitAcc L D psi rhop A)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       (!(X:num -> 'V).
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          (!(c:num).
             c < D.N ==>
             (!(t:'V).
                L.Mem t (CL_Model_LfpDatum_idx L D psi rhop c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (D.Phi psi rhop X c) t) <=>
                     (?(j:num) (fs:'V list).
                        CL_Model_LfpDatum_HFits L D psi rhop X t c j fs /\ x = D.inj psi c j fs)))))) /\
    (!(mm:num).
       mm < D.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (ass:'V list) (is:'V list).
          CL_Semantics_SpineFit L rho (D.params psi) ass ==>
          CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) (D.ids mm psi) is ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (acval (CL_Model_LfpDatum_member D mm) psi))
            (ass ++ is) =
            CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi (CL_Semantics_consList ass rho) mm)
              (CL_Semantics_tupW L (D.u mm psi) is))) /\
    (!(psi:CL_Name -> num).
       D.w psi = 0 ==> (!(c:num) (j:num) (fs:'V list). D.inj psi c j fs = CL_SetTheory_pt L)) /\
    (!(psi:CL_Name -> num).
       D.w psi <> 0 ==>
       (!(c:num).
          c < D.N ==>
          (!(j:num) (fs:'V list) (j':num) (fs':'V list).
             j < D.nctors c ==>
             j' < D.nctors c ==>
             LENGTH fs = LENGTH (D.fields psi c j) ==>
             LENGTH fs' = LENGTH (D.fields psi c j') ==>
             D.inj psi c j fs = D.inj psi c j' fs' ==>
             j = j' /\ fs = fs'))) /\
    (!(c:num).
       c < D.N ==>
       (!(j:num) (psi:CL_Name -> num) (rho:num -> 'V) (ass:'V list) (fs:'V list) (t:'V).
          CL_Semantics_SpineFit L rho (D.params psi) ass ==>
          L.Mem t (CL_Model_LfpDatum_idx L D psi (CL_Semantics_consList ass rho) c) ==>
          CL_Model_LfpDatum_HFits L D psi (CL_Semantics_consList ass rho)
            (CL_Model_LfpDatum_carrier L D psi (CL_Semantics_consList ass rho))
            t
            c
            j
            fs ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (acval (D.ctorName c j) psi)) (ass ++ fs) =
            D.inj psi c j fs)) /\
    (!(mm:num). mm < D.k ==> (!(psi:CL_Name -> num). LENGTH (D.pars mm psi) = LENGTH (D.params psi))) /\
    (!(mm:num).
       mm < D.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rho ==>
          CL_Semantics_Sat L (REVERSE (D.pars mm psi)) rho)) /\
    (!(mm:num).
       mm < D.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.pars mm psi)) rho ==>
          CL_Semantics_Sat L (REVERSE (D.params psi)) rho)) /\
    CL_Model_LfpResIdxFit L D /\
    (!(psi:CL_Name -> num).
       D.w psi <> 0 ==> (!(c:num) (j:num) (fs:'V list). D.inj psi c j fs <> CL_SetTheory_pt L)) /\
    (!(psi:CL_Name -> num) (psi':CL_Name -> num).
       D.w psi <> 0 ==>
       D.w psi' <> 0 ==>
       (!(c:num) (j:num) (fs:'V list). D.inj psi c j fs = D.inj psi' c j fs)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
       D.w psi <> 0 ==>
       (!(X:num -> 'V).
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                CL_Semantics_FieldsOkB L (D.w psi) (CL_Model_LfpDatum_frame L D psi rhop X)
                  (D.fields psi c j)))))
End

(* Lean: ConLeche.Model.LfpClause.congr  Model_Env_BlockLfp.lean:478 *)
Theorem CL_Model_LfpClause_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          (!(mm:num).
             mm < D.k ==> acval' (CL_Model_LfpDatum_member D mm) = acval (CL_Model_LfpDatum_member D mm)) ==>
          (!(c:num).
             c < D.N ==> (!(j:num). j < D.nctors c ==> acval' (D.ctorName c j) = acval (D.ctorName c j))) ==>
          CL_Model_LfpClause L acval' D))
Proof
  PURE_REWRITE_TAC [CL_Model_LfpClause_def] >>
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac
  >- (
    `acval' (CL_Model_LfpDatum_member D mm) = acval (CL_Model_LfpDatum_member D mm)`
      by (qpat_x_assum `!m. _ ==> acval' (CL_Model_LfpDatum_member D m) = _`
            (qspec_then `mm` mp_tac) >> simp []) >>
    asm_rewrite_tac [] >> first_x_assum irule >> simp [])
  >- (
    `j < D.nctors c` by fs [CL_Model_LfpDatum_HFits_def] >>
    `acval' (D.ctorName c j) = acval (D.ctorName c j)`
      by (qpat_x_assum `!c. _ ==> !j. _ ==> acval' (D.ctorName c j) = _`
            (qspec_then `c` mp_tac) >> simp []) >>
    asm_rewrite_tac [] >>
    qpat_x_assum `!cc. cc < D.N ==> !jj pp rr aa ff tt. _ ==> _ ==> _ ==> _ = D.inj pp cc jj ff`
      (qspec_then `c` (fn h =>
         qpat_x_assum `c < D.N` (fn hc =>
           qspecl_then [`j`, `psi`, `rho`, `ass`, `fs`, `t`] mp_tac (MP h hc)))) >>
    simp [])
QED

fun lfp_use th args =
  qpat_x_assum `CL_SetTheory L`
    (fn h => assume_tac h >> qspecl_then args mp_tac (MATCH_MP th h));

val lfp_fields =
  qpat_x_assum `CL_Model_LfpClause L acval D`
    (strip_assume_tac o PURE_REWRITE_RULE [CL_Model_LfpClause_def]);

val lfp_fit =
  qpat_x_assum `!p r. _ ==> ?A. _ /\ CL_Model_LfpDatum_FitAcc _ _ _ _ A`
    (qspecl_then [`psi`, `rhop`] mp_tac) >> simp [] >> strip_tac;

(* Lean: ConLeche.Model.LfpClause.acc  Model_Env_BlockLfp.lean:504 *)
Theorem CL_Model_LfpClause_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          CL_SetTheory_AccW L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)))
Proof
  rpt strip_tac >> lfp_fields >> lfp_fit >>
  PURE_REWRITE_TAC [CL_SetTheory_AccW_def] >> qexists_tac `A` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  lfp_use CL_Model_LfpDatum_FitAcc_accTuple [`D`, `psi`, `rhop`, `A`] >>
  simp []
QED

(* Lean: ConLeche.Model.LfpClause.fitsMono  Model_Env_BlockLfp.lean:510 *)
Theorem CL_Model_LfpClause_fitsMono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          (!(X:num -> 'V) (Y:num -> 'V).
             CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
             CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) Y ==>
             CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi rhop) X Y ==>
             (!(c:num).
                c < D.N ==>
                (!(t:'V) (j:num) (fs:'V list).
                   CL_Model_LfpDatum_HFits L D psi rhop X t c j fs ==>
                   CL_Model_LfpDatum_HFits L D psi rhop Y t c j fs)))))
Proof
  rpt strip_tac >> lfp_fields >> lfp_fit >>
  lfp_use CL_Model_LfpDatum_FitAcc_mono [`D`, `psi`, `rhop`, `A`] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpClause.closed  Model_Env_BlockLfp.lean:520 *)
Theorem CL_Model_LfpClause_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          (?(L1:num -> 'V).
             CL_SetTheory_IsClosedTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop)
               (D.Phi psi rhop)
               L1)))
Proof
  rpt strip_tac >>
  `CL_SetTheory_AccW L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)`
    by (lfp_use CL_Model_LfpClause_acc [`acval`, `D`] >> metis_tac []) >>
  lfp_fields >>
  lfp_use CL_SetTheory_AccW_closed [`D.w psi`, `D.N`, `CL_Model_LfpDatum_idx L D psi rhop`, `D.Phi psi rhop`] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpClause.mono  Model_Env_BlockLfp.lean:527 *)
Theorem CL_Model_LfpClause_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          CL_SetTheory_MonoTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)))
Proof
  rpt strip_tac >>
  `CL_SetTheory_AccW L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)`
    by (lfp_use CL_Model_LfpClause_acc [`acval`, `D`] >> metis_tac []) >>
  irule CL_SetTheory_AccW_mono >> simp []
QED

(* Lean: ConLeche.Model.LfpClause.carrier_eq  Model_Env_BlockLfp.lean:533 *)
Theorem CL_Model_LfpClause_carrier_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          (!(c:num).
             c < D.N ==>
             D.Phi psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) c =
               CL_Model_LfpDatum_carrier L D psi rhop c)))
Proof
  rpt strip_tac >>
  `?G. CL_SetTheory_IsClosedTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop) G`
    by (lfp_use CL_Model_LfpClause_closed [`acval`, `D`] >> metis_tac []) >>
  `CL_SetTheory_MonoTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)`
    by (lfp_use CL_Model_LfpClause_mono [`acval`, `D`] >> metis_tac []) >>
  lfp_fields >> PURE_REWRITE_TAC [CL_Model_LfpDatum_carrier_def] >>
  lfp_use CL_SetTheory_lfpTuple_eq [`D.w psi`, `D.N`, `CL_Model_LfpDatum_idx L D psi rhop`, `D.Phi psi rhop`] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpClause.carrier_case  Model_Env_BlockLfp.lean:539 *)
Theorem CL_Model_LfpClause_carrier_case:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          (!(c:num).
             c < D.N ==>
             (!(t:'V).
                L.Mem t (CL_Model_LfpDatum_idx L D psi rhop c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi rhop c) t) ==>
                   (?(j:num) (fs:'V list).
                      CL_Model_LfpDatum_HFits L D psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) t c j fs /\
                      x = D.inj psi c j fs))))))
Proof
  rpt strip_tac >>
  `D.Phi psi rhop (CL_Model_LfpDatum_carrier L D psi rhop) c =
   CL_Model_LfpDatum_carrier L D psi rhop c`
    by (lfp_use CL_Model_LfpClause_carrier_eq [`acval`, `D`] >> metis_tac []) >>
  `CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop)
     (CL_Model_LfpDatum_carrier L D psi rhop)`
    by (simp [CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem]) >>
  lfp_fields >>
  qpat_x_assum `!p r. _ ==> !U. _ ==> !cc. _ ==> !tt. _ ==> !xx. _ <=> _`
    (qspecl_then [`psi`, `rhop`] mp_tac) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpClause.fibre_holes  Model_Env_BlockLfp.lean:550 *)
Theorem CL_Model_LfpClause_fibre_holes:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          (!(X:num -> 'V).
             CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
             (!(c:num).
                c < D.N ==>
                (!(t:'V).
                   L.Mem t (CL_Model_LfpDatum_idx L D psi rhop c) ==>
                   (!(x:'V).
                      L.Mem x (CL_SetTheory_app L (D.Phi psi rhop X c) t) <=>
                        (?(j:num) (fs:'V list).
                           CL_Model_LfpDatum_HFits L D psi rhop X t c j fs /\ x = D.inj psi c j fs)))))))
Proof
  rpt strip_tac >> lfp_fields >>
  qpat_x_assum `!p r. _ ==> !U. _ ==> !cc. _ ==> !tt. _ ==> !xx. _ <=> _`
    (qspecl_then [`psi`, `rhop`] mp_tac) >> metis_tac []
QED
