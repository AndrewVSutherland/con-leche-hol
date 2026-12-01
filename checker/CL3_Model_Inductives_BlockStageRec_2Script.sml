Theory CL3_Model_Inductives_BlockStageRec_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Env CLT_Kernel_Name CL3_Model_Inductives_BlockStageRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.bareOf  Model_Inductives_BlockStageRec.lean:64 *)
Definition CL_Model_bareOf_def:
  (CL_Model_bareOf : (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_ConstantVal # num) list)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) =
    MAP
      (\(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
         (FST r, FST (SND (SND r))))
      rs
End

(* Lean: ConLeche.Model.bareOf_map_name  Model_Inductives_BlockStageRec.lean:68 *)
Theorem CL_Model_bareOf_map_name:
  !(rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_Model_bareOf rs) =
      MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs
Proof
  simp [CL_Model_bareOf_def, MAP_MAP_o, o_DEF]
QED

(* Lean: ConLeche.Model.mem_bareOf  Model_Inductives_BlockStageRec.lean:72 *)
Theorem CL_Model_mem_bareOf:
  !(rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (x:CL_ConstantVal # num).
    MEM x (CL_Model_bareOf rs) ==>
    (?(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). MEM r rs /\ FST x = FST r)
Proof
  PURE_REWRITE_TAC [CL_Model_bareOf_def, MEM_MAP] >>
  rpt gen_tac >> strip_tac >> metis_tac [FST]
QED
