Theory CL3_Model_Inductives_BlockDatum_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_SetModel_TupleTower CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_3
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_7
  CL3_Model_Inductives_BlockAssembly_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Verify_Inductives_BlockInv_1
  CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_4 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_SetModel_TaggedSum_1 CL3_Model_Inductives_BlockDatum_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.withPhi  Model_Inductives_BlockDatum.lean:94 *)
Definition CL_Model_BlockData_withPhi_def:
  (CL_Model_BlockData_withPhi : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> 'V CL_Model_BlockData)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData) =
    <| nP := d.nP ;
       k := d.k ;
       nInst := d.nInst ;
       resSort := d.resSort ;
       isProp := d.isProp ;
       large := d.large ;
       memberNames := d.memberNames ;
       nIdxs := d.nIdxs ;
       telescope := d.telescope ;
       ppsM := d.ppsM ;
       uM := d.uM ;
       ctorsM := d.ctorsM ;
       idxF := d.idxF ;
       dsF := d.dsF ;
       esF := d.esF ;
       srcsF := d.srcsF ;
       fvsPF := d.fvsPF ;
       xFvsF := d.xFvsF ;
       xrestF := d.xrestF ;
       absFF := d.absFF ;
       nfFF := d.nfFF ;
       Phi := (\(psi:CL_Name -> num) (rhop:num -> 'V).
               CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop) ;
       inj := (\(psi:CL_Name -> num) (x:num) (j:num) (fs:'V list).
               if CL_Model_BlockData_w d psi = 0 then
                 CL_SetTheory_pt L
               else
                 CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))) |>
End

(* Lean: ConLeche.Model.blockDataOf  Model_Inductives_BlockDatum.lean:104 *)
Definition CL_Model_blockDataOf_def:
  (CL_Model_blockDataOf : 'V CL_SetTheory_ops -> CL_BlockShape -> (num -> CL_Model_BlockMemberPick) -> (num -> (CL_Name -> num) -> num) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> 'V CL_Model_BlockData)
    (L:'V CL_SetTheory_ops)
    (q:CL_BlockShape)
    (pk:num -> CL_Model_BlockMemberPick)
    (uOf:num -> (CL_Name -> num) -> num)
    (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) =
    CL_Model_BlockData_withPhi L (CL_Model_blockDataPre L q pk uOf ppsOf)
End
