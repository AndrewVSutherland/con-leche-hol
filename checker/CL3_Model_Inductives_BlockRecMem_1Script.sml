Theory CL3_Model_Inductives_BlockRecMem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CL_Semantics_Tower_TowerKit_1 CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecTyAV  Model_Inductives_BlockRecMem.lean:73 *)
Definition CL_Model_blockRecTyAV_def:
  (CL_Model_blockRecTyAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_Name -> num) -> num -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (psi:CL_Name -> num)
    (c:num) =
    CL_Option_getD
      (case oEL c rs of NONE => NONE | SOME r => CL_Verify_denote acval envC psi 0 (FST r).type)
      CL_Term_instInhabitedTerm
End

(* Lean: ConLeche.Model.blockRecRdsAV  Model_Inductives_BlockRecMem.lean:81 *)
Definition CL_Model_blockRecRdsAV_def:
  (CL_Model_blockRecRdsAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_Name -> num) -> num -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (psi:CL_Name -> num)
    (c:num) =
    CL_Option_getD
      (OPTION_MAP (\(x:CL_Term_Term list # CL_Term_Term). FST x)
         (CL_Semantics_stripPisAV (CL_BlockShape_majorIdxAt p c + 1)
            (CL_Model_blockRecTyAV acval envC rs psi c)))
      []
End

(* Lean: ConLeche.Model.blockRecConclAV  Model_Inductives_BlockRecMem.lean:90 *)
Definition CL_Model_blockRecConclAV_def:
  (CL_Model_blockRecConclAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_Name -> num) -> num -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (psi:CL_Name -> num)
    (c:num) =
    CL_Option_getD
      (OPTION_MAP (\(x:CL_Term_Term list # CL_Term_Term). SND x)
         (CL_Semantics_stripPisAV (CL_BlockShape_majorIdxAt p c + 1)
            (CL_Model_blockRecTyAV acval envC rs psi c)))
      CL_Term_instInhabitedTerm
End

(* Lean: ConLeche.Model.blockRecTyAV_eq  Model_Inductives_BlockRecMem.lean:98 *)
Theorem CL_Model_blockRecTyAV_eq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (psi:CL_Name -> num) (c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) (ta:CL_Term_Term).
    oEL c rs = SOME r ==>
    CL_Verify_denote acval envC psi 0 (FST r).type = SOME ta ==>
    CL_Model_blockRecTyAV acval envC rs psi c = ta
Proof
  rpt strip_tac >> simp [CL_Model_blockRecTyAV_def, CL_Option_getD_def]
QED
