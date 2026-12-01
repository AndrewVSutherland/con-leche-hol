Theory CL3_Model_Inductives_BlockRecAssembly_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecAcv_of_notin  Model_Inductives_BlockRecAssembly.lean:171 *)
Theorem CL_Model_blockRecAcv_of_notin:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (n:CL_Name).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> n <> (FST r).name) ==>
    CL_Model_blockRecAcv acval envC rs s eqs n = acval n
Proof
  rw [CL_Model_blockRecAcv_def] >>
  irule CL_Model_blockRecAcvOf_of_ne >>
  simp [MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRecAcv_at  Model_Inductives_BlockRecAssembly.lean:180 *)
Theorem CL_Model_blockRecAcv_at:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list).
    ALL_DISTINCT
      (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs) ==>
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==>
       (!(psi:CL_Name -> num).
          CL_Model_blockRecAcv acval envC rs s eqs (FST r).name psi =
            CL_Semantics_blockRecAV (s psi) (LENGTH rs) (CL_Model_blockRecTyAV acval envC rs psi) (eqs psi)
              i))
Proof
  rpt strip_tac >>
  `oEL i (MAP (\x. (FST x).name) rs) = SOME (FST r).name` by
    fs [oEL_EQ_EL, EL_MAP] >>
  `CL_Model_blockRecAcv acval envC rs s eqs (FST r).name =
   (\p. CL_Model_blockRecLeafAV acval envC rs s eqs p i)` by
    (simp [CL_Model_blockRecAcv_def] >>
     irule CL_Model_blockRecAcvOf_at >> simp [] >> metis_tac []) >>
  simp [CL_Model_blockRecLeafAV_def]
QED
