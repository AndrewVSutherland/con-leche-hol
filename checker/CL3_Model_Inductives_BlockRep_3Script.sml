Theory CL3_Model_Inductives_BlockRep_3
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
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.tup  Model_Inductives_BlockRep.lean:184 *)
Definition CL_Model_BlockData_tup_def:
  (CL_Model_BlockData_tup : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (c:num)
    (is:'V list) =
    CL_Semantics_tupW L (d.uM c psi) is
End

(* Lean: ConLeche.Model.BlockData.DeclaredFit  Model_Inductives_BlockRep.lean:194 *)
Definition CL_Model_BlockData_DeclaredFit_def:
  (CL_Model_BlockData_DeclaredFit : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> 'V -> num -> num -> 'V list -> bool)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (t:'V)
    (c:num)
    (j:num)
    (fs:'V list) <=>
    j < LENGTH (d.ctorsM c) /\
    CL_Semantics_SpineFit L rhop (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) fs /\
    (!(l:num).
       l < LENGTH (CL_Model_BlockData_IdsM d c psi) ==>
       CL_Semantics_interp L (CL_Semantics_consList fs rhop)
         (CL_List_getD (CL_List_getD (CL_Model_BlockData_Ess d c psi) j []) l CL_Term_instInhabitedTerm) =
         CL_SetTheory_Tower_projS L l t)
End

(* Lean: ConLeche.Model.BlockCtorFacts  Model_Inductives_BlockRep.lean:208 *)
Definition CL_Model_BlockCtorFacts_def:
  (CL_Model_BlockCtorFacts : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> num -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (c:num)
    (j:num)
    (ctor:CL_ConstantVal # num) <=>
    CL_Env_findQ env (FST ctor).name =
      SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)) /\
    (FST ctor).levelParams = lps /\
    CL_Model_BlockCtorDataI L env m (CL_Model_BlockData_memberName d c) lps (FST ctor) d.nP (SND ctor)
      (CL_Model_BlockData_nIdxAt d c)
      d.resSort
      d.isProp
      d.large
      (d.idxF c j)
      (d.dsF c j)
      (d.esF c j)
      (d.srcsF c j)
      (d.fvsPF c j)
      (d.xFvsF c j)
      (d.xrestF c j)
End

(* Lean: ConLeche.Model.BlockCtorRead  Model_Inductives_BlockRep.lean:218 *)
Definition CL_Model_BlockCtorRead_def:
  (CL_Model_BlockCtorRead : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> num -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (c:num)
    (j:num)
    (ctor:CL_ConstantVal # num) <=>
    CL_Model_BlockCtorDataI L env m (CL_Model_BlockData_memberName d c) lps (FST ctor) d.nP (SND ctor)
      (CL_Model_BlockData_nIdxAt d c)
      d.resSort
      d.isProp
      d.large
      (d.idxF c j)
      (d.dsF c j)
      (d.esF c j)
      (d.srcsF c j)
      (d.fvsPF c j)
      (d.xFvsF c j)
      (d.xrestF c j)
End

(* Lean: ConLeche.Model.BlockData.absF  Model_Inductives_BlockRep.lean:243 *)
Definition CL_Model_BlockData_absF_def:
  (CL_Model_BlockData_absF : 'V CL_Model_BlockData -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    d.absFF c j psi
End

(* Lean: ConLeche.Model.BlockData.absE  Model_Inductives_BlockRep.lean:247 *)
Definition CL_Model_BlockData_absE_def:
  (CL_Model_BlockData_absE : 'V CL_Model_BlockData -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    MAP
      (\(x:CL_Term_Term).
         CL_Term_Term_liftN d.k x (LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j [])))
      (CL_List_getD (CL_Model_BlockData_Ess d c psi) j [])
End

(* Lean: ConLeche.Model.BlockData.toLfp  Model_Inductives_BlockRep.lean:261 *)
Definition CL_Model_BlockData_toLfp_def:
  (CL_Model_BlockData_toLfp : 'V CL_Model_BlockData -> 'V CL_Model_LfpDatum) (d:'V CL_Model_BlockData) =
    <| names := d.memberNames ;
       k := d.k ;
       N := CL_Model_BlockData_N d ;
       w := CL_Model_BlockData_w d ;
       params := CL_Model_BlockData_params d ;
       pars := (\(m:num) (psi:CL_Name -> num). TAKE d.nP (d.ppsM m psi)) ;
       ids := (\(c:num) (psi:CL_Name -> num). CL_Model_BlockData_IdsM d c psi) ;
       u := (\(c:num) (psi:CL_Name -> num). d.uM c psi) ;
       Phi := d.Phi ;
       inj := d.inj ;
       nctors := (\(c:num). LENGTH (d.ctorsM c)) ;
       ctorName := (\(c:num) (j:num).
                    (FST (CL_List_getD (d.ctorsM c) j (CL_instInhabitedConstantVal, 0))).name) ;
       fields := CL_Model_BlockData_absF d ;
       resIdx := CL_Model_BlockData_absE d |>
End
