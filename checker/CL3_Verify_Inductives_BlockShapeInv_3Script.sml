Theory CL3_Verify_Inductives_BlockShapeInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_Expr
  CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.readBlock_declared  Verify_Inductives_BlockShapeInv.lean:311 *)
Theorem CL_readBlock_declared:
  !(nPd:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_readBlock nPd block = CL_Except_ok p ==>
    (!(ms:CL_MemberShape). MEM ms p.members ==> ms.declared = ms.cvT)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_readBlock_inv) >>
  simp [CL_BlockShapeOk_def] >> strip_tac >>
  gen_tac >>
  qpat_x_assum `p.members = _` (fn th => simp [th,MEM_MAP]) >>
  rw [] >> simp [CL_MemberShape_accfupds,CL_MemberShape_accessors]
QED

(* Lean: ConLeche.blockSplitRecs_names  Verify_Inductives_BlockShapeInv.lean:323 *)
Theorem CL_blockSplitRecs_names:
  !(block:CL_ConstantInfo list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplitRecs block = SOME rs ==>
    (!(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
       MEM r rs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST r).name))
Proof
  Induct_on `block` >- simp [CL_blockSplitRecs_def] >>
  Cases_on `h` >> simp [Once CL_blockSplitRecs_def] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.blockSplitCtors_names  Verify_Inductives_BlockShapeInv.lean:339 *)
Theorem CL_blockSplitCtors_names:
  !(block:CL_ConstantInfo list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplitCtors block = SOME (cs, rs) ==>
    (!(c:CL_ConstantVal # (num # num)).
       MEM c cs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST c).name)) /\
    (!(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
       MEM r rs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST r).name))
Proof
  Induct_on `block`
  >- (simp [Once CL_blockSplitCtors_def,CL_blockSplitRecs_def]) >>
  Cases_on `h` >> simp [Once CL_blockSplitCtors_def] >>
  rpt strip_tac >> TRY (PairCases_on `q`) >> gvs [] >>
  TRY (drule_all CL_blockSplitRecs_names >> simp []) >>
  metis_tac [CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.blockSplit_names  Verify_Inductives_BlockShapeInv.lean:364 *)
Theorem CL_blockSplit_names:
  !(block:CL_ConstantInfo list) (cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
    (!(cv:CL_ConstantVal).
       MEM cv cvTs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = cv.name)) /\
    (!(c:CL_ConstantVal # (num # num)).
       MEM c cs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST c).name)) /\
    (!(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
       MEM r rs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST r).name))
Proof
  Induct_on `block`
  >- (simp [Once CL_blockSplit_def,CL_blockSplitCtors_def,CL_blockSplitRecs_def]) >>
  Cases_on `h` >> simp [Once CL_blockSplit_def] >>
  rpt strip_tac >> TRY (PairCases_on `q`) >> gvs [] >>
  FIRST
    [qpat_x_assum `CL_blockSplitCtors _ = SOME _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP CL_blockSplitCtors_names) >>
     first_assum irule >> FIRST_ASSUM ACCEPT_TAC,
     metis_tac [CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def]]
QED

Triviality mem_allCtors:
  !p c. MEM c (CL_BlockShape_allCtors p) ==>
        ?ms. MEM ms p.members /\ MEM c ms.ctors
Proof
  simp [CL_BlockShape_allCtors_def,MEM_FLAT,MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.readBlock_names  Verify_Inductives_BlockShapeInv.lean:391 *)
Theorem CL_readBlock_names:
  !(nPd:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_readBlock nPd block = CL_Except_ok p ==>
    (!(ms:CL_MemberShape).
       MEM ms p.members ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = ms.declared.name)) /\
    (!(c:CL_ConstantVal # num).
       MEM c (CL_BlockShape_allCtors p) ==>
       (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = (FST c).name)) /\
    (!(rc:CL_RecShape).
       MEM rc p.recs ==> (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = rc.cvR.name))
Proof
  rpt gen_tac >> disch_then (fn th =>
    assume_tac (MATCH_MP CL_readBlock_declared th) >>
    mp_tac (MATCH_MP CL_readBlock_inv th)) >>
  simp [CL_BlockShapeOk_def] >> strip_tac >>
  drule CL_blockSplit_names >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `p.members = _` (fn eq =>
        qpat_x_assum `MEM (_:CL_MemberShape) p.members` (fn th =>
          assume_tac th >> strip_assume_tac
            (MATCH_MP CL_blockMembers_mem (ONCE_REWRITE_RULE [eq] th)))) >>
      metis_tac [])
  >- (gen_tac >> disch_then (strip_assume_tac o MATCH_MP mem_allCtors) >>
      qpat_x_assum `p.members = _` (fn eq =>
        qpat_x_assum `MEM (_:CL_MemberShape) p.members` (fn th =>
          strip_assume_tac
            (MATCH_MP CL_blockMembers_mem (ONCE_REWRITE_RULE [eq] th)))) >>
      qpat_x_assum `MEM _ (CL_blockGroups _ _ _ _ _)` (fn th =>
        qpat_x_assum `MEM _ (_:CL_MemberShape).ctors`
          (mp_tac o MATCH_MP (MATCH_MP CL_mem_blockGroups th))) >>
      simp [MEM_MAP] >>
      rw [] >> metis_tac [pairTheory.FST])
  >- (gen_tac >> qpat_x_assum `p.recs = _` (fn th => simp [th,MEM_MAP]) >>
      rw [] >> simp [CL_RecShape_accfupds,CL_RecShape_accessors] >> metis_tac [])
QED
