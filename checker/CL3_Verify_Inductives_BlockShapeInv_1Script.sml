Theory CL3_Verify_Inductives_BlockShapeInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_Env CLT_Kernel_Level
  CLT_Kernel_Expr CLT3_Prelude CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockMemberCounts_length  Verify_Inductives_BlockShapeInv.lean:30 *)
Theorem CL_blockMemberCounts_length:
  !(nPd:num) (k:num) (nC:num) (names:CL_Name list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list) (cvTs:CL_ConstantVal list) (m:num) (nIdxs:num list).
    CL_blockMemberCounts nPd k nC names rs m cvTs = CL_Except_ok nIdxs ==> LENGTH nIdxs = LENGTH cvTs
Proof
  rpt gen_tac >> qid_spec_tac `nIdxs` >> qid_spec_tac `m` >>
  Induct_on `cvTs` >> simp [CL_blockMemberCounts_def] >>
  rpt gen_tac >> CASE_TAC >> simp [] >>
  Cases_on `CL_blockMemberCounts nPd k nC names rs (m + 1) cvTs` >>
  fs [CL_Except_map_def] >> strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.mem_blockGroups  Verify_Inductives_BlockShapeInv.lean:57 *)
Theorem CL_mem_blockGroups:
  !(names:CL_Name list) (lps:CL_Name list) (nP:num) (k:num) (cs:(CL_ConstantVal # num) list) (g:(CL_ConstantVal # num) list).
    MEM g (CL_blockGroups names lps nP k cs) ==> (!(c:CL_ConstantVal # num). MEM c g ==> MEM c cs)
Proof
  rw [CL_blockGroups_def] >> fs [MEM_MAP] >> gvs [MEM_FILTER]
QED

(* Lean: ConLeche.blockGroups_length  Verify_Inductives_BlockShapeInv.lean:71 *)
Theorem CL_blockGroups_length:
  !(names:CL_Name list) (lps:CL_Name list) (nP:num) (k:num) (cs:(CL_ConstantVal # num) list).
    LENGTH (CL_blockGroups names lps nP k cs) = k
Proof
  rw [CL_blockGroups_def, LENGTH_COUNT_LIST]
QED

Theorem blockShape_mem_zip:
  !xs ys z. MEM z (ZIP (xs, ys)) ==> MEM (FST z) xs /\ MEM (SND z) ys
Proof
  Induct >> simp [ZIP_def] >> gen_tac >> Cases >> simp [ZIP_def] >>
  rpt gen_tac >> strip_tac >> gvs [] >> res_tac >> simp []
QED

(* Lean: ConLeche.blockMembers_mem  Verify_Inductives_BlockShapeInv.lean:81 *)
Theorem CL_blockMembers_mem:
  !(cvTs:CL_ConstantVal list) (nIdxs:num list) (groups:(CL_ConstantVal # num) list list) (ms:CL_MemberShape).
    MEM ms
      (MAP
         (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
            (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
         (ZIP (ZIP (cvTs, nIdxs), groups))) ==>
    MEM ms.cvT cvTs /\ MEM ms.ctors groups
Proof
  rw [MEM_MAP] >> gvs [] >> metis_tac [blockShape_mem_zip]
QED

(* Lean: ConLeche.blockMembers_proj  Verify_Inductives_BlockShapeInv.lean:94 *)
Theorem CL_blockMembers_proj:
  !(cvTs:CL_ConstantVal list) (nIdxs:num list) (groups:(CL_ConstantVal # num) list list).
    LENGTH nIdxs = LENGTH cvTs ==>
    LENGTH groups = LENGTH cvTs ==>
    MAP (\(x:CL_MemberShape). x.cvT)
      (MAP
         (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
            (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
         (ZIP (ZIP (cvTs, nIdxs), groups))) =
      cvTs /\
    MAP (\(x:CL_MemberShape). x.nIdx)
      (MAP
         (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
            (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
         (ZIP (ZIP (cvTs, nIdxs), groups))) =
      nIdxs /\
    MAP (\(x:CL_MemberShape). x.ctors)
      (MAP
         (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
            (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
         (ZIP (ZIP (cvTs, nIdxs), groups))) =
      groups
Proof
  Induct >> rpt gen_tac >> Cases_on `nIdxs` >> Cases_on `groups` >>
  simp [ZIP_def] >> metis_tac []
QED

(* Lean: ConLeche.BlockShapeOk  Verify_Inductives_BlockShapeInv.lean:125 *)
Definition CL_BlockShapeOk_def:
  (CL_BlockShapeOk : num -> CL_ConstantInfo list -> CL_BlockShape -> bool) (nPd:num)
    (block:CL_ConstantInfo list)
    (p:CL_BlockShape) <=>
    p.nP = nPd /\
    (p.isProp <=> CL_Level_isEquiv p.resSort CL_Level_zero = SOME T) /\
    p.members <> [] /\
    (!(ms:CL_MemberShape). MEM ms p.members ==> ms.cvT.levelParams = CL_BlockShape_lps p) /\
    (!(c:CL_ConstantVal # num).
       MEM c (CL_BlockShape_allCtors p) ==> (FST c).levelParams = CL_BlockShape_lps p) /\
    (p.large ==> ~MEM p.elim (CL_BlockShape_lps p)) /\
    (~p.large ==> p.elim = CL_Name_anonymous) /\
    (?(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list) (nIdxs:num list).
       CL_blockSplit block = SOME (cvTs, (cs, rs)) /\
       LENGTH cvTs = CL_BlockShape_k p /\
       LENGTH rs = LENGTH p.recs /\
       LENGTH nIdxs = CL_BlockShape_k p /\
       CL_blockMemberCounts nPd (CL_BlockShape_k p) (LENGTH cs) (CL_BlockShape_memberNames p) rs 0 cvTs =
         CL_Except_ok nIdxs /\
       (!(c:CL_ConstantVal # (num # num)). MEM c cs ==> FST (SND c) = p.nP) /\
       p.members =
         MAP
           (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
              (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
           (ZIP
              (ZIP (cvTs, nIdxs),
               CL_blockGroups (CL_BlockShape_memberNames p) (CL_BlockShape_lps p) p.nP (CL_BlockShape_k p)
                 (MAP (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) cs))) /\
       p.recs =
         MAP
           (\(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
              (<| cvR := FST r ; rP := FST (SND (SND r)) ; mI := FST (SND r) ; tgt := CL_recTargetOf (CL_BlockShape_memberNames p) (FST (SND r)) (FST r).type ; rules := SND (SND (SND (SND r))) ; isK := FST (SND (SND (SND r))) |> : CL_RecShape))
           rs)
End

(* Lean: ConLeche.readBlock_inv_aux  Verify_Inductives_BlockShapeInv.lean:158 *)
Theorem CL_readBlock_inv_aux:
  !(nPd:num) (block:CL_ConstantInfo list) (p:CL_BlockShape) (cvT0:CL_ConstantVal) (cvTs':CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list) (nIdxs:num list).
    CL_blockSplit block = SOME (cvT0 :: cvTs', (cs, rs)) ==>
    CL_blockMemberCounts nPd (LENGTH (cvT0 :: cvTs')) (LENGTH cs)
      (MAP (\(x:CL_ConstantVal). x.name) (cvT0 :: cvTs'))
      rs
      0
      (cvT0 :: cvTs') =
      CL_Except_ok nIdxs ==>
    (!(c:CL_ConstantVal). MEM c (cvT0 :: cvTs') ==> c.levelParams = cvT0.levelParams) ==>
    (!(c:CL_ConstantVal # (num # num)).
       MEM c cs ==> FST (SND c) = nPd /\ (FST c).levelParams = cvT0.levelParams) ==>
    p.nP = nPd ==>
    (p.isProp <=> CL_Level_isEquiv p.resSort CL_Level_zero = SOME T) ==>
    (p.large ==> ~MEM p.elim cvT0.levelParams) ==>
    (~p.large ==> p.elim = CL_Name_anonymous) ==>
    p.members =
      MAP
        (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
           (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
        (ZIP
           (ZIP (cvT0 :: cvTs', nIdxs),
            CL_blockGroups (MAP (\(x:CL_ConstantVal). x.name) (cvT0 :: cvTs')) cvT0.levelParams nPd
              (LENGTH (cvT0 :: cvTs'))
              (MAP (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) cs))) ==>
    p.recs =
      MAP
        (\(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
           (<| cvR := FST r ; rP := FST (SND (SND r)) ; mI := FST (SND r) ; tgt := CL_recTargetOf (MAP (\(x:CL_ConstantVal). x.name) (cvT0 :: cvTs')) (FST (SND r)) (FST r).type ; rules := SND (SND (SND (SND r))) ; isK := FST (SND (SND (SND r))) |> : CL_RecShape))
        rs ==>
    CL_BlockShapeOk nPd block p
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  disch_tac >> disch_tac >> disch_tac >> disch_tac >>
  disch_tac >> disch_tac >> disch_tac >> disch_tac >>
  drule CL_blockMemberCounts_length >> strip_tac >>
  qabbrev_tac `gs = CL_blockGroups
    (MAP (\(x:CL_ConstantVal). x.name) (cvT0 :: cvTs'))
    cvT0.levelParams nPd (LENGTH (cvT0 :: cvTs'))
    (MAP (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) cs)` >>
  `LENGTH gs = LENGTH (cvT0 :: cvTs')`
    by simp [Abbr `gs`, CL_blockGroups_length] >>
  mp_tac (Q.SPECL [`cvT0 :: cvTs'`, `nIdxs`, `gs`] CL_blockMembers_proj) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `p.members = MAP _ _` (fn th =>
    REWRITE_TAC [GSYM th] >> assume_tac th) >>
  strip_tac >>
  `CL_BlockShape_k p = LENGTH (cvT0 :: cvTs')`
    by (rw [CL_BlockShape_k_def] >>
        qpat_x_assum `MAP _ p.members = cvT0 :: cvTs'`
          (mp_tac o AP_TERM ``LENGTH : CL_ConstantVal list -> num``) >> simp []) >>
  `p.members <> [] /\ CL_BlockShape_lps p = cvT0.levelParams`
    by (qpat_x_assum `MAP _ p.members = cvT0 :: cvTs'` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        REWRITE_TAC [CL_BlockShape_lps_def] >> Cases_on `p.members` >>
        simp [CL_List_headQ_def, CL_Option_getD_def] >> rw []) >>
  `CL_BlockShape_memberNames p = MAP (\(x:CL_ConstantVal). x.name) (cvT0 :: cvTs')`
    by (qpat_x_assum `MAP _ p.members = cvT0 :: cvTs'`
          (fn th => REWRITE_TAC [GSYM th]) >>
        simp [CL_BlockShape_memberNames_def, MAP_MAP_o, o_DEF]) >>
  `LENGTH rs = LENGTH p.recs` by simp [] >>
  `!ms. MEM ms p.members ==> ms.cvT.levelParams = CL_BlockShape_lps p`
    by (gen_tac >> disch_tac >>
        qpat_x_assum `p.members = MAP _ _` (fn eq =>
          qpat_x_assum `MEM ms p.members` (strip_assume_tac o
            MATCH_MP CL_blockMembers_mem o REWRITE_RULE [eq])) >>
        qpat_x_assum `!c. MEM c (cvT0 :: cvTs') ==> _`
          (qspec_then `ms.cvT` mp_tac) >> asm_rewrite_tac []) >>
  `!c. MEM c (CL_BlockShape_allCtors p) ==> (FST c).levelParams = CL_BlockShape_lps p`
    by (qpat_x_assum `MAP _ p.members = gs` (fn eq =>
          REWRITE_TAC [CL_BlockShape_allCtors_def, eq, MEM_FLAT]) >>
        gen_tac >> disch_then (qx_choose_then `gg` strip_assume_tac) >>
        qunabbrev_tac `gs` >>
        qpat_x_assum `MEM gg (CL_blockGroups _ _ _ _ _)`
          (mp_tac o MATCH_MP CL_mem_blockGroups) >>
        disch_then (fn th => qpat_x_assum `MEM c gg` (mp_tac o MATCH_MP th)) >>
        simp [MEM_MAP] >> rpt strip_tac >>
        qpat_x_assum `!c. MEM c cs ==> _` (qspec_then `c'` mp_tac) >>
        simp []) >>
  `p.large ==> ~MEM p.elim (CL_BlockShape_lps p)` by asm_rewrite_tac [] >>
  `!c. MEM c cs ==> FST (SND c) = nPd`
    by (rpt strip_tac >> res_tac) >>
  REWRITE_TAC [CL_BlockShapeOk_def] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`cvT0 :: cvTs'`, `cs`, `rs`, `nIdxs`] >>
  qunabbrev_tac `gs` >>
  asm_rewrite_tac []
QED
