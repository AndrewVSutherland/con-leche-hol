Theory CL3_Model_Inductives_BlockRecGraph_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Core CLT_SetTheory_Derive_Sep CL_SetTheory_Derive_Sep_1 CLT_Term_Syntax CLT_Semantics_Interp
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockDeclaredFitRel  Model_Inductives_BlockRecGraph.lean:58 *)
Definition CL_Model_blockDeclaredFitRel_def:
  (CL_Model_blockDeclaredFitRel : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> (num -> num) -> 'V list -> num -> 'V -> num -> 'V list -> bool)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (mem:num -> num)
    (xs:'V list)
    (c:num)
    (i:'V)
    (j:num)
    (fs:'V list) <=>
    CL_Model_BlockData_DeclaredFit L d psi (CL_Semantics_consList (TAKE d.nP xs) rho) i (mem c) j fs
End

(* Lean: ConLeche.Model.graphDecG  Model_Inductives_BlockRecGraph.lean:69 *)
Definition CL_Model_graphDecG_def:
  (CL_Model_graphDecG : 'V CL_SetTheory_ops -> ('V list -> num -> 'V) -> (num -> num -> 'V list -> 'V) -> (num -> num) -> num -> ('V list -> num -> 'V -> num -> 'V list -> bool) -> 'V list -> 'V -> num # (num # 'V list) -> bool)
    (L:'V CL_SetTheory_ops)
    (Is:'V list -> num -> 'V)
    (injX:num -> num -> 'V list -> 'V)
    (nCt:num -> num)
    (KK:num)
    (fit:'V list -> num -> 'V -> num -> 'V list -> bool)
    (xs:'V list)
    (u:'V)
    (e:num # (num # 'V list)) <=>
    FST e < KK /\
    FST (SND e) < nCt (FST e) /\
    (?(i:'V).
       L.Mem i (Is xs (FST e)) /\
       fit xs (FST e) i (FST (SND e)) (SND (SND e)) /\
       u = CL_SetTheory_tagged L (FST e) i (injX (FST e) (FST (SND e)) (SND (SND e))))
End

(* Lean: ConLeche.Model.graphPredG  Model_Inductives_BlockRecGraph.lean:81 *)
Definition CL_Model_graphPredG_def:
  (CL_Model_graphPredG : 'V CL_SetTheory_ops -> ('V list -> num -> 'V) -> ('V list -> num -> 'V) -> num -> ('V list -> num -> num -> 'V list -> 'V -> bool) -> 'V list -> num # (num # 'V list) -> 'V)
    (L:'V CL_SetTheory_ops)
    (Is:'V list -> num -> 'V)
    (Cr:'V list -> num -> 'V)
    (KK:num)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (xs:'V list)
    (e:num # (num # 'V list)) =
    CL_SetTheory_sep L (CL_SetTheory_unionSet L KK (Is xs) (Cr xs))
      (call xs (FST e) (FST (SND e)) (SND (SND e)))
End

(* Lean: ConLeche.Model.mem_graphPredG  Model_Inductives_BlockRecGraph.lean:88 *)
Theorem CL_Model_mem_graphPredG:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (KK:num) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (xs:'V list) (e:num # (num # 'V list)) (v:'V).
       L.Mem v (CL_Model_graphPredG L Is Cr KK call xs e) <=>
         L.Mem v (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) /\
         call xs (FST e) (FST (SND e)) (SND (SND e)) v)
Proof
  simp [CL_Model_graphPredG_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.Model.blockGraphStep  Model_Inductives_BlockRecGraph.lean:95 *)
Definition CL_Model_blockGraphStep_def:
  (CL_Model_blockGraphStep : 'V CL_SetTheory_ops -> (num -> 'V) -> (num -> num -> CL_Term_Term) -> ('V list -> num -> num -> 'V list -> 'V -> 'V list) -> 'V list -> num # (num # 'V list) -> 'V -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (Rb0:num -> num -> CL_Term_Term)
    (ihv:'V list -> num -> num -> 'V list -> 'V -> 'V list)
    (xs:'V list)
    (e:num # (num # 'V list))
    (g:'V) =
    CL_Semantics_interp L
      (CL_Semantics_consList (ihv xs (FST e) (FST (SND e)) (SND (SND e)) g)
         (CL_Semantics_consList (xs ++ SND (SND e)) rho))
      (Rb0 (FST e) (FST (SND e)))
End
