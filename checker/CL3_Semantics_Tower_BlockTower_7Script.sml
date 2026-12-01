Theory CL3_Semantics_Tower_BlockTower_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Const
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CL_SetTheory_Derive_Univ_1 CLT_SetModel_Value CL_SetModel_Ops_3
  CLT_SetModel_Ops CL3_Term_Const_1 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.uf_le_levMax  Semantics_Tower_BlockTower.lean:386 *)
Theorem CL_Semantics_uf_le_levMax:
  !(k:num) (w:num) (uf:num -> num) (m:num). m < k ==> uf m <= CL_Term_levMax (CL_Semantics_blockUs k w uf)
Proof
  metis_tac [CL_Semantics_blockUs_lt, CL_Term_lv_le_levMax]
QED

(* Lean: ConLeche.Semantics.univ_uf_mem_blockS  Semantics_Tower_BlockTower.lean:392 *)
Theorem CL_Semantics_univ_uf_mem_blockS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (m:num).
       m < k ==> L.Mem (CL_SetTheory_univ L (uf m)) (CL_SetTheory_univ L (CL_Semantics_blockS k w uf)))
Proof
  rpt strip_tac >>
  `uf m + 1 <= CL_Semantics_blockS k w uf` by
    simp [CL_Semantics_blockS_def, CL_Term_tupleIdxSort_def,
          CL_Semantics_uf_le_levMax] >>
  metis_tac [CL_SetTheory_univ_mono, CL_SetTheory_Subset_def,
             CL_SetTheory_univ_mem_univ]
QED

(* Lean: ConLeche.Semantics.famSpace_mem_blockR  Semantics_Tower_BlockTower.lean:396 *)
Theorem CL_Semantics_famSpace_mem_blockR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (m:num).
       m < k ==>
       (!(II:'V).
          L.Mem II (CL_SetTheory_univ L (uf m)) ==>
          L.Mem (CL_SetModel_lfpFamSpace L w II) (CL_SetTheory_univ L (CL_Semantics_blockR k w uf))))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetModel_lfpFamSpace L w II)
     (CL_SetTheory_univ L (MAX (uf m) (w + 1)))` by
    (simp [CL_SetModel_lfpFamSpace_def] >>
     mp_tac (Q.SPECL [`L`, `uf (m:num)`, `w + 1`, `II`,
                       `\x. CL_SetTheory_univ L w`] CL_SetModel_piV_mem_univ) >>
     simp [CL_SetTheory_univ_mem_univ]) >>
  `MAX (uf m) (w + 1) <= CL_Semantics_blockR k w uf` by
    simp [CL_Semantics_blockR_def, CL_Term_tupleFamSort_def,
          CL_Semantics_blockUs_top, MAX_LE, CL_Semantics_uf_le_levMax] >>
  metis_tac [CL_SetTheory_univ_mono, CL_SetTheory_Subset_def]
QED
