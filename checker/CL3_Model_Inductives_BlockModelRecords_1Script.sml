Theory CL3_Model_Inductives_BlockModelRecords_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetModel_TupleTower CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Subst CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
  CL3_Semantics_Tower_BlockTower_5
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockCtorsStage.idxOkAt  Model_Inductives_BlockModelRecords.lean:47 *)
Theorem CL_Model_BlockCtorsStage_idxOkAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envI:CL_Env) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (FF:num) (A:num -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
       0 < d.k ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
          (!(c:num).
             c < CL_Model_BlockData_N d ==>
             CL_Semantics_IdxOk L (d.uM c psi) rhop (CL_Model_BlockData_IdsM d c psi))))
Proof
  rpt strip_tac >>
  fs [CL_Model_BlockCtorsStage_def, CL_Model_BlockData_N_def,
      CL_Model_BlockData_params_def, CL_Semantics_BlockIdxOk_def] >>
  qpat_x_assum `!m. m < d.k ==> !psi rhop. _ ==> !c. c < d.k ==> _`
    (qspec_then `0` mp_tac) >>
  simp [] >> disch_then (qspecl_then [`psi`, `rhop`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.blockHoleFib_of_records  Model_Inductives_BlockModelRecords.lean:59 *)
Theorem CL_Model_blockHoleFib_of_records:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envI:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (FF:num) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
          CL_Model_BlockCtorsCore L envC mo d lps formers p1 isRec A d.k ==>
          0 < d.k ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             d.Phi psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop) ==>
          (!(psi:CL_Name -> num) (c:num) (j:num) (fs:'V list).
             d.inj psi c j fs =
               (if CL_Model_BlockData_w d psi = 0 then
                  CL_SetTheory_pt L
                else
                  CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (!(X:num -> 'V).
                CL_SetTheory_InTupleSpace L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                  (CL_Model_BlockData_idx L d psi rhop)
                  X ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   (!(t:'V).
                      L.Mem t (CL_Model_BlockData_idx L d psi rhop c) ==>
                      (!(x:'V).
                         L.Mem x (CL_SetTheory_app L (d.Phi psi rhop X c) t) <=>
                           (?(j:num) (fs:'V list).
                              CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop X t c j fs /\
                              x = d.inj psi c j fs))))))))
Proof
  rpt strip_tac >>
  `CL_Model_BlockHoleFacts L envC mo d lps` by
    metis_tac [CL_Model_blockHoleFacts_of_stage] >>
  `CL_Model_LfpDatum_HoleTmOk L (CL_Model_BlockData_toLfp d) psi rhop` by
    (rw [CL_Model_LfpDatum_HoleTmOk_def, CL_Model_BlockData_toLfp_def] >>
     `m < CL_Model_BlockData_N d` by
       (simp [CL_Model_BlockData_N_def] >> decide_tac) >>
     `CL_Semantics_IdxOk L (d.uM m psi) rhop (CL_Model_BlockData_IdsM d m psi)` by
       metis_tac [CL_Model_BlockCtorsStage_idxOkAt] >>
     fs [CL_Semantics_IdxOk_def]) >>
  `!j. j < LENGTH (d.ctorsM c) ==>
       LENGTH (CL_Model_BlockData_absE d psi c j) = LENGTH (CL_Model_BlockData_IdsM d c psi)` by
    (fs [CL_Model_BlockHoleFacts_def, CL_Model_BlockData_absE_def] >> metis_tac []) >>
  `(CL_Model_BlockData_toLfp d).k <= (CL_Model_BlockData_toLfp d).N` by
    simp [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def] >>
  mp_tac (MATCH_MP (Q.SPEC `L` CL_Model_LfpDatum_holeOp_fibre)
                   (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  disch_then (qspecl_then [`CL_Model_BlockData_toLfp d`, `psi`, `rhop`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`X`, `c`] mp_tac) >>
  simp [CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_idx_def,
        GSYM CL_Model_BlockData_idx_def] >>
  disch_then (qspecl_then [`t`] mp_tac) >> simp [] >>
  disch_then (qspec_then `x` mp_tac) >>
  simp [CL_Model_BlockData_toLfp_def]
QED
