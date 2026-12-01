Theory CL3_Model_Inductives_BlockRecAssembly_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CL_Kernel_Name_1 CLT_Kernel_Expr CLT_Kernel_Env CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_BlockRecAssembly_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecAcvOf  Model_Inductives_BlockRecAssembly.lean:78 *)
Definition CL_Model_blockRecAcvOf_def:
  (CL_Model_blockRecAcvOf : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name list -> ((CL_Name -> num) -> num -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (base:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (names:CL_Name list)
    (leaf:(CL_Name -> num) -> num -> CL_Term_Term)
    (n:CL_Name)
    (psi:CL_Name -> num) =
    case CL_List_findIdxQ (\(x:CL_Name). x = n) names of SOME (i:num) => leaf psi i | NONE => base n psi
End

Theorem blockRec_findIdx_go_none[local]:
  !xs n k. ~MEM n xs ==> CL_List_findIdxQ_go (\x. x = n) xs k = NONE
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >> metis_tac []
QED

Theorem blockRec_findIdx_go_at[local]:
  !xs i n k. ALL_DISTINCT xs /\ oEL i xs = SOME n ==>
    CL_List_findIdxQ_go (\x. x = n) xs k = SOME (k + i)
Proof
  Induct >> simp [oEL_def] >> rpt gen_tac >> Cases_on `i` >>
  simp [oEL_def, CL_List_findIdxQ_go_def] >> strip_tac >>
  `h <> n` by metis_tac [oEL_EQ_EL, EL_MEM] >> simp [] >>
  `k + SUC n' = (k + 1) + n'` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRecAcvOf_of_ne  Model_Inductives_BlockRecAssembly.lean:89 *)
Theorem CL_Model_blockRecAcvOf_of_ne:
  !(base:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (names:CL_Name list) (leaf:(CL_Name -> num) -> num -> CL_Term_Term) (n:CL_Name).
    (!(m:CL_Name). MEM m names ==> n <> m) ==> CL_Model_blockRecAcvOf base names leaf n = base n
Proof
  rw [FUN_EQ_THM, CL_Model_blockRecAcvOf_def, CL_List_findIdxQ_def] >>
  `~MEM n names` by metis_tac [] >> simp [blockRec_findIdx_go_none]
QED

(* Lean: ConLeche.Model.blockRecAcvOf_at  Model_Inductives_BlockRecAssembly.lean:99 *)
Theorem CL_Model_blockRecAcvOf_at:
  !(base:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (names:CL_Name list) (leaf:(CL_Name -> num) -> num -> CL_Term_Term).
    ALL_DISTINCT names ==>
    (!(i:num) (n:CL_Name).
       oEL i names = SOME n ==>
       CL_Model_blockRecAcvOf base names leaf n = (\(psi:CL_Name -> num). leaf psi i))
Proof
  rw [FUN_EQ_THM, CL_Model_blockRecAcvOf_def, CL_List_findIdxQ_def] >>
  drule_all_then (qspecl_then [`0`] mp_tac) blockRec_findIdx_go_at >> simp []
QED

(* Lean: ConLeche.Model.blockRecLeafAV  Model_Inductives_BlockRecAssembly.lean:132 *)
Definition CL_Model_blockRecLeafAV_def:
  (CL_Model_blockRecLeafAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num) -> ((CL_Name -> num) -> CL_Term_Term list) -> (CL_Name -> num) -> num -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (s:(CL_Name -> num) -> num)
    (eqs:(CL_Name -> num) -> CL_Term_Term list)
    (psi:CL_Name -> num)
    (i:num) =
    CL_Semantics_blockRecAV (s psi) (LENGTH rs) (CL_Model_blockRecTyAV acval envC rs psi) (eqs psi) i
End

(* Lean: ConLeche.Model.blockRecAcv  Model_Inductives_BlockRecAssembly.lean:145 *)
Definition CL_Model_blockRecAcv_def:
  (CL_Model_blockRecAcv : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num) -> ((CL_Name -> num) -> CL_Term_Term list) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (s:(CL_Name -> num) -> num)
    (eqs:(CL_Name -> num) -> CL_Term_Term list) =
    CL_Model_blockRecAcvOf acval
      (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs)
      (CL_Model_blockRecLeafAV acval envC rs s eqs)
End
