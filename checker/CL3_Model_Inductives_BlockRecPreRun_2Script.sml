Theory CL3_Model_Inductives_BlockRecPreRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecPreRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCarrier_case  Model_Inductives_BlockRecPreRun.lean:75 *)
Theorem CL_Model_blockCarrier_case:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L env mo names d ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                (!(t:'V).
                   L.Mem t (CL_Model_BlockData_idx L d psi rhop c) ==>
                   (!(x:'V).
                      L.Mem x
                        (CL_SetTheory_app L
                           (CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                              (CL_Model_BlockData_idx L d psi rhop)
                              (d.Phi psi rhop)
                              c)
                           t) ==>
                      (?(j:num) (fs:'V list).
                         CL_Model_BlockData_DeclaredFit L d psi rhop t c j fs /\ x = d.inj psi c j fs)))))))
Proof
  rpt strip_tac >>
  ‘CL_SetTheory_MapsTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
     (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop)’
    by (qpat_x_assum ‘CL_Model_BlockModelAt _ _ _ _ _’ mp_tac >>
        simp[CL_Model_BlockModelAt_def] >> strip_tac >> first_x_assum drule >> simp[]) >>
  drule_all CL_Model_BlockModelAt_closed >> disch_tac >>
  drule_all CL_Model_BlockModelAt_mono >> disch_tac >>
  drule_then (qspecl_then [‘CL_Model_BlockData_w d psi’,‘CL_Model_BlockData_N d’,
          ‘CL_Model_BlockData_idx L d psi rhop’,‘d.Phi psi rhop’] mp_tac) CL_SetTheory_app_lfpTuple_eq >>
  disch_then (qspecl_then [‘c’,‘t’] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  gvs[] >>
  qpat_x_assum ‘CL_Model_BlockModelAt _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE[CL_Model_BlockModelAt_def]) >>
  metis_tac[CL_SetTheory_lfpTuple_mem]
QED

(* Lean: ConLeche.Model.blockRecIs  Model_Inductives_BlockRecPreRun.lean:114 *)
Definition CL_Model_blockRecIs_def:
  (CL_Model_blockRecIs : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> (num -> CL_Term_Term list) -> (num -> num) -> 'V list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (pdoms:num -> CL_Term_Term list)
    (mem:num -> num)
    (xs:'V list)
    (c:num) =
    if CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) /\
       CL_Semantics_SpineFit L rho (pdoms c) xs then
      CL_Model_BlockData_idx L d psi (CL_Semantics_consList (TAKE d.nP xs) rho) (mem c)
    else
      CL_SetTheory_empty L
End

(* Lean: ConLeche.Model.blockRecIs_pos  Model_Inductives_BlockRecPreRun.lean:133 *)
Theorem CL_Model_blockRecIs_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rho:num -> 'V) (pdoms:num -> CL_Term_Term list) (mem:num -> num) (xs:'V list) (c:num).
       CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) ==>
       CL_Semantics_SpineFit L rho (pdoms c) xs ==>
       CL_Model_blockRecIs L d psi rho pdoms mem xs c =
         CL_Model_BlockData_idx L d psi (CL_Semantics_consList (TAKE d.nP xs) rho) (mem c))
Proof
  rw[CL_Model_blockRecIs_def]
QED

(* Lean: ConLeche.Model.blockRecIs_neg  Model_Inductives_BlockRecPreRun.lean:140 *)
Theorem CL_Model_blockRecIs_neg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rho:num -> 'V) (pdoms:num -> CL_Term_Term list) (mem:num -> num) (xs:'V list) (c:num).
       ~(CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) /\
         CL_Semantics_SpineFit L rho (pdoms c) xs) ==>
       CL_Model_blockRecIs L d psi rho pdoms mem xs c = CL_SetTheory_empty L)
Proof
  rpt strip_tac >> simp[CL_Model_blockRecIs_def] >> COND_CASES_TAC >> gvs[]
QED

(* Lean: ConLeche.Model.blockRecIs_fits  Model_Inductives_BlockRecPreRun.lean:147 *)
Theorem CL_Model_blockRecIs_fits:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rho:num -> 'V) (pdoms:num -> CL_Term_Term list) (mem:num -> num) (xs:'V list) (c:num) (i:'V).
       L.Mem i (CL_Model_blockRecIs L d psi rho pdoms mem xs c) ==>
       CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) /\
       CL_Semantics_SpineFit L rho (pdoms c) xs)
Proof
  rpt strip_tac >> CCONTR_TAC >>
  qpat_x_assum ‘L.Mem _ _’ mp_tac >> rw[CL_Model_blockRecIs_def] >> fs[] >>
  metis_tac[CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.Model.blockRecCr  Model_Inductives_BlockRecPreRun.lean:162 *)
Definition CL_Model_blockRecCr_def:
  (CL_Model_blockRecCr : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> (num -> num) -> 'V list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (mem:num -> num)
    (xs:'V list)
    (c:num) =
    CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
      (CL_Model_BlockData_idx L d psi (CL_Semantics_consList (TAKE d.nP xs) rho))
      (d.Phi psi (CL_Semantics_consList (TAKE d.nP xs) rho))
      (mem c)
End
