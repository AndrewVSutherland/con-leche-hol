Theory CL3_Model_Inductives_BlockRep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData  Model_Inductives_BlockRep.lean:84 *)
Datatype:
  CL_Model_BlockData = <|
    nP : num ;
    k : num ;
    nInst : num ;
    resSort : CL_Level ;
    isProp : bool ;
    large : bool ;
    memberNames : CL_Name list ;
    nIdxs : num list ;
    telescope : num -> CL_ConstantVal option ;
    ppsM : num -> (CL_Name -> num) -> CL_Term_Term list ;
    uM : num -> (CL_Name -> num) -> num ;
    ctorsM : num -> (CL_ConstantVal # num) list ;
    idxF : num -> num -> CL_Expr list ;
    dsF : num -> num -> (CL_Name -> num) -> CL_Term_Term list ;
    esF : num -> num -> (CL_Name -> num) -> CL_Term_Term list ;
    srcsF : num -> num -> num option list ;
    fvsPF : num -> num -> CL_Expr list ;
    xFvsF : num -> num -> CL_Expr list ;
    xrestF : num -> num -> CL_Expr ;
    absFF : num -> num -> (CL_Name -> num) -> CL_Term_Term list ;
    nfFF : num -> num -> CL_Expr ;
    Phi : (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> num -> 'V ;
    inj : (CL_Name -> num) -> num -> num -> 'V list -> 'V
  |>
End

(* Lean: ConLeche.Model.BlockData.N  Model_Inductives_BlockRep.lean:146 *)
Definition CL_Model_BlockData_N_def:
  (CL_Model_BlockData_N : 'V CL_Model_BlockData -> num) (d:'V CL_Model_BlockData) = d.k + d.nInst
End

(* Lean: ConLeche.Model.BlockData.w  Model_Inductives_BlockRep.lean:149 *)
Definition CL_Model_BlockData_w_def:
  (CL_Model_BlockData_w : 'V CL_Model_BlockData -> (CL_Name -> num) -> num) (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num) =
    CL_Level_eval psi d.resSort
End

(* Lean: ConLeche.Model.BlockData.memberName  Model_Inductives_BlockRep.lean:152 *)
Definition CL_Model_BlockData_memberName_def:
  (CL_Model_BlockData_memberName : 'V CL_Model_BlockData -> num -> CL_Name) (d:'V CL_Model_BlockData)
    (mm:num) =
    CL_List_getD d.memberNames mm CL_Name_anonymous
End

(* Lean: ConLeche.Model.BlockData.nIdxAt  Model_Inductives_BlockRep.lean:155 *)
Definition CL_Model_BlockData_nIdxAt_def:
  (CL_Model_BlockData_nIdxAt : 'V CL_Model_BlockData -> num -> num) (d:'V CL_Model_BlockData) (mm:num) =
    CL_List_getD d.nIdxs mm 0
End

(* Lean: ConLeche.Model.BlockData.params  Model_Inductives_BlockRep.lean:158 *)
Definition CL_Model_BlockData_params_def:
  (CL_Model_BlockData_params : 'V CL_Model_BlockData -> (CL_Name -> num) -> CL_Term_Term list)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num) =
    TAKE d.nP (d.ppsM 0 psi)
End

(* Lean: ConLeche.Model.BlockData.IdsM  Model_Inductives_BlockRep.lean:162 *)
Definition CL_Model_BlockData_IdsM_def:
  (CL_Model_BlockData_IdsM : 'V CL_Model_BlockData -> num -> (CL_Name -> num) -> CL_Term_Term list)
    (d:'V CL_Model_BlockData)
    (c:num)
    (psi:CL_Name -> num) =
    DROP d.nP (d.ppsM c psi)
End

(* Lean: ConLeche.Model.BlockData.cds  Model_Inductives_BlockRep.lean:166 *)
Definition CL_Model_BlockData_cds_def:
  (CL_Model_BlockData_cds : 'V CL_Model_BlockData -> num -> (CL_Name -> num) -> (CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list)
    (d:'V CL_Model_BlockData)
    (c:num)
    (psi:CL_Name -> num) =
    CL_Model_fixCtorDataList (d.dsF c) (d.esF c) (\(x:num). []) (\(x:num) (x1:CL_Name -> num). [])
      (\(x:num) (x1:CL_Name -> num). [])
      psi
      (d.ctorsM c)
      0
End

(* Lean: ConLeche.Model.BlockData.Fss  Model_Inductives_BlockRep.lean:172 *)
Definition CL_Model_BlockData_Fss_def:
  (CL_Model_BlockData_Fss : 'V CL_Model_BlockData -> num -> (CL_Name -> num) -> CL_Term_Term list list)
    (d:'V CL_Model_BlockData)
    (c:num)
    (psi:CL_Name -> num) =
    CL_Model_fssOfR d.nP (CL_Model_BlockData_cds d c psi)
End

(* Lean: ConLeche.Model.BlockData.Ess  Model_Inductives_BlockRep.lean:176 *)
Definition CL_Model_BlockData_Ess_def:
  (CL_Model_BlockData_Ess : 'V CL_Model_BlockData -> num -> (CL_Name -> num) -> CL_Term_Term list list)
    (d:'V CL_Model_BlockData)
    (c:num)
    (psi:CL_Name -> num) =
    CL_Model_essOfR (CL_Model_BlockData_cds d c psi)
End
