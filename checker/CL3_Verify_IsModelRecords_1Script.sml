Theory CL3_Verify_IsModelRecords_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Prelude CLT3_IsModel CLT3_Kernel_Env CLT3_Kernel_Basis
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Install
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_ExprOps CL3_Verify_Inductives_IotaRead_1
  CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3 CL3_Kernel_Install_1
  CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Kernel_Inductives_BlockInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecRule.unfired  Verify_IsModelRecords.lean:47 *)
Definition CL_RecRule_unfired_def:
  (CL_RecRule_unfired : CL_RecRule -> CL_RecRule) (rl:CL_RecRule) =
    (<| ctor := rl.ctor ; nfields := rl.nfields ; fire := CL_RecRuleFire_plain ; rhs := rl.rhs |> : CL_RecRule)
End

(* Lean: ConLeche.StoredAs  Verify_IsModelRecords.lean:50 *)
Definition CL_StoredAs_def:
  (CL_StoredAs : CL_ConstantInfo -> CL_ConstantInfo -> bool) (ci:CL_ConstantInfo) (c:CL_ConstantInfo) <=>
    CL_ConstantInfo_toConstantVal ci = CL_ConstantInfo_toConstantVal c /\
    (!(cv:CL_ConstantVal) (v:CL_Expr) (h:CL_ReducibilityHint).
       c = CL_ConstantInfo_defnInfo cv v h ==> ci = c) /\
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
       (?(isK':bool) (rules':CL_RecRule list).
          ci = CL_ConstantInfo_recInfo cv mI rP isK' rules' /\
          MAP CL_RecRule_unfired rules' = MAP CL_RecRule_unfired rules)) /\
    (!(cvj:CL_ConstantVal) (cnP:num) (nF:num) (TT:CL_Name).
       c = CL_ConstantInfo_ctorInfo cvj cnP nF TT ==>
       (?(nF':num) (T':CL_Name). ci = CL_ConstantInfo_ctorInfo cvj cnP nF' T'))
End

(* Lean: ConLeche.mem_constantsOf  Verify_IsModelRecords.lean:75 *)
Theorem CL_mem_constantsOf:
  !(ds:CL_Declaration list) (c:CL_ConstantInfo).
    MEM c (CL_constantsOf ds) <=> (?(d:CL_Declaration). MEM d ds /\ MEM c (CL_Declaration_constants d))
Proof
  simp [CL_constantsOf_def, MEM_FLAT, MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.RecordsStored  Verify_IsModelRecords.lean:85 *)
Definition CL_RecordsStored_def:
  (CL_RecordsStored : (CL_ConstantInfo -> bool) -> CL_Env -> bool) (R:CL_ConstantInfo -> bool) (env:CL_Env) <=>
    !(c:CL_ConstantInfo).
      R c ==>
      (?(ci:CL_ConstantInfo).
         CL_Env_findQ env (CL_ConstantInfo_name c) = SOME ci /\
         CL_StoredAs ci c /\
         (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
            c = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
            CL_RecReads (CL_Env_findQ env) ci \/
            (?(k:CL_QuotKind) (cv1:CL_ConstantVal). ci = CL_quotAt k cv1)))
End

(* Lean: ConLeche.StoredAs.refl  Verify_IsModelRecords.lean:93 *)
Theorem CL_StoredAs_refl:
  !(c:CL_ConstantInfo). CL_StoredAs c c
Proof
  simp [CL_StoredAs_def] >> metis_tac []
QED

(* Lean: ConLeche.mem_of_blockSplitRecs  Verify_IsModelRecords.lean:124 *)
Theorem CL_mem_of_blockSplitRecs:
  !(block:CL_ConstantInfo list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplitRecs block = SOME rs ==>
    (!(b:CL_ConstantInfo).
       MEM b block ==>
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          b = CL_ConstantInfo_recInfo cv mI rP isK rules /\ MEM (cv, (mI, (rP, (isK, rules)))) rs))
Proof
  Induct_on `block` >> simp [CL_blockSplitRecs_def] >>
  Cases_on `h` >> simp [CL_blockSplitRecs_def, OPTION_MAP_EQ_SOME] >>
  rw [] >> simp [] >> first_x_assum (drule_then drule) >> metis_tac []
QED


(* Lean: ConLeche.mem_of_blockSplitCtors  Verify_IsModelRecords.lean:141 *)
Theorem CL_mem_of_blockSplitCtors:
  !(block:CL_ConstantInfo list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplitCtors block = SOME (cs, rs) ==>
    (!(b:CL_ConstantInfo).
       MEM b block ==>
       (?(cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
          b = CL_ConstantInfo_ctorInfo cv nP nF TT /\ MEM (cv, (nP, nF)) cs) \/
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          b = CL_ConstantInfo_recInfo cv mI rP isK rules /\ MEM (cv, (mI, (rP, (isK, rules)))) rs))
Proof
  Induct_on `block` >> simp [] >>
  Cases_on `h` >> simp [CL_blockSplitCtors_def, OPTION_MAP_EQ_SOME, EXISTS_PROD] >>
  rw [] >> simp [] >>
  TRY (qpat_x_assum `CL_blockSplitRecs _ = SOME _`
         (irule o MATCH_MP CL_mem_of_blockSplitRecs) >> simp [] >> NO_TAC) >>
  TRY (fs [CL_blockSplitRecs_def, OPTION_MAP_EQ_SOME] >> NO_TAC) >>
  first_x_assum (drule_then drule) >> strip_tac >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.mem_of_blockSplit  Verify_IsModelRecords.lean:165 *)
Theorem CL_mem_of_blockSplit:
  !(block:CL_ConstantInfo list) (cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
    CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
    (!(b:CL_ConstantInfo).
       MEM b block ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps). b = CL_ConstantInfo_indInfo cv caps /\ MEM cv cvTs) \/
       (?(cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
          b = CL_ConstantInfo_ctorInfo cv nP nF TT /\ MEM (cv, (nP, nF)) cs) \/
       (?(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          b = CL_ConstantInfo_recInfo cv mI rP isK rules /\ MEM (cv, (mI, (rP, (isK, rules)))) rs))
Proof
  Induct_on `block` >> simp [] >>
  Cases_on `h` >> simp [CL_blockSplit_def, OPTION_MAP_EQ_SOME, EXISTS_PROD] >>
  rw [] >> simp [] >>
  TRY (fs [CL_blockSplitCtors_def, CL_blockSplitRecs_def, OPTION_MAP_EQ_SOME, EXISTS_PROD] >> NO_TAC) >>
  TRY (first_x_assum (drule_then drule) >> strip_tac >> simp [] >> metis_tac [] >> NO_TAC) >>
  qpat_x_assum `CL_blockSplitCtors _ = SOME _`
    (fn th => let val h = fst (listSyntax.dest_cons (rand (lhs (concl th))))
                  val cover = MATCH_MP CL_mem_of_blockSplitCtors th
              in (first_assum (fn mem =>
                    let val (b,_) = listSyntax.dest_mem (concl mem)
                    in mp_tac (SPEC b cover) end) ORELSE mp_tac (SPEC h cover)) >> simp [] end)
QED

(* Lean: ConLeche.mem_blockRecs  Verify_IsModelRecords.lean:190 *)
Theorem CL_mem_blockRecs:
  !(p:CL_BlockShape) (rc:CL_RecShape) (l:CL_RecShape list).
    MEM rc l ==>
    MEM
      (CL_ConstantInfo_recInfo rc.cvR rc.mI rc.rP rc.isK
         (MAP
            (\(x:CL_RecRule).
               (<| ctor := x.ctor ; nfields := x.nfields ; fire := CL_recFire p rc ; rhs := x.rhs |> : CL_RecRule))
            rc.rules))
      (CL_blockRecs p l)
Proof
  rpt gen_tac >> Induct_on `l` >> simp [CL_blockRecs_def] >> metis_tac []
QED

(* Lean: ConLeche.inj_of_nodup_map  Verify_IsModelRecords.lean:197 *)
Theorem CL_inj_of_nodup_map:
  !(f:'alpha -> 'beta) (l:'alpha list).
    ALL_DISTINCT (MAP f l) ==> (!(a:'alpha) (b:'alpha). MEM a l ==> MEM b l ==> f a = f b ==> a = b)
Proof
  gen_tac >> Induct_on `l` >> simp [MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.BlockRead  Verify_IsModelRecords.lean:208 *)
Definition CL_BlockRead_def:
  (CL_BlockRead : num -> CL_ConstantInfo list -> bool) (nP:num) (block:CL_ConstantInfo list) <=>
    ?(p:CL_BlockShape).
      CL_readBlock nP block = CL_Except_ok p /\
      ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p)) /\
      (!(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
         CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
         MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p) =
           MAP (\(x:CL_ConstantVal # (num # num)). (FST x).name) cs)
End

Theorem CL_records_zipIdx_mem:
  !xs j (cv:CL_ConstantVal). MEM cv xs ==> ?i. MEM (cv,i) (CL_List_zipIdx xs j)
Proof
  Induct >> simp [CL_List_zipIdx_def] >> metis_tac []
QED

Theorem CL_records_former_stored:
  !(p:CL_BlockShape) (cv:CL_ConstantVal) caps.
    MEM cv (MAP (\ms. ms.declared) p.members) ==>
    ?ci. MEM ci (CL_blockConstants p) /\ CL_StoredAs ci (CL_ConstantInfo_indInfo cv caps)
Proof
  rpt strip_tac >>
  drule (GEN_ALL (Q.SPECL [`xs`,`0`,`cv`] CL_records_zipIdx_mem)) >>
  strip_tac >>
  qabbrev_tac `ci = CL_ConstantInfo_indInfo cv (CL_blockCapsAt p i (CL_blockIsRec p))` >>
  `MEM ci (CL_blockFormers p (CL_blockIsRec p))` by
    (simp [Abbr`ci`, CL_blockFormers_def, MEM_MAP] >> qexists_tac `(cv,i)` >> simp []) >>
  qexists_tac `ci` >> simp [CL_blockConstants_def, MEM_APPEND] >>
  simp [Abbr`ci`, CL_StoredAs_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem CL_records_ctor_stored:
  !(p:CL_BlockShape) cv np nfield tn.
    np = p.nP /\ (?ms. MEM ms p.members /\ MEM (cv,nfield) ms.ctors) ==>
    ?ci. MEM ci (CL_blockConstants p) /\ CL_StoredAs ci (CL_ConstantInfo_ctorInfo cv np nfield tn)
Proof
  rw [] >>
  qabbrev_tac `ci = CL_ConstantInfo_ctorInfo cv p.nP nfield ms.cvT.name` >>
  qexists_tac `ci` >>
  qsuff_tac `MEM ci (CL_blockCtors p)` >-
    simp [CL_blockConstants_def, MEM_APPEND, Abbr`ci`, CL_StoredAs_def, CL_ConstantInfo_toConstantVal_def] >>
  simp [Abbr`ci`,CL_blockCtors_def, CL_BlockShape_ctorGroups_def, MEM_FLAT, MEM_MAP] >>
  qexists_tac `MAP (\c. CL_ConstantInfo_ctorInfo (FST c) p.nP (SND c) ms.cvT.name) ms.ctors` >>
  conj_tac >-
    (qexists_tac `(ms.cvT.name,ms.ctors)` >> simp [] >> qexists_tac `ms` >> simp []) >>
  simp [MEM_MAP] >> qexists_tac `(cv,nfield)` >> simp []
QED

Theorem CL_records_rec_stored:
  !(p:CL_BlockShape) cv mi rp k rs.
    MEM (<| cvR := cv ; mI := mi ; rP := rp ; isK := k ; rules := rs ;
             tgt := CL_recTargetOf (CL_BlockShape_memberNames p) mi cv.type |> : CL_RecShape) p.recs ==>
    ?ci. MEM ci (CL_blockConstants p) /\ CL_StoredAs ci (CL_ConstantInfo_recInfo cv mi rp k rs)
Proof
  rpt strip_tac >>
  qabbrev_tac `rc = (<| cvR := cv ; mI := mi ; rP := rp ; isK := k ; rules := rs ;
                        tgt := CL_recTargetOf (CL_BlockShape_memberNames p) mi cv.type |> : CL_RecShape)` >>
  qabbrev_tac `fired = MAP (\(x:CL_RecRule). <| ctor := x.ctor; nfields := x.nfields;
                                                  fire := CL_recFire p rc; rhs := x.rhs |>) rs` >>
  qexists_tac `CL_ConstantInfo_recInfo cv mi rp k fired` >> conj_tac >-
    (qspecl_then [`p`,`rc`,`p.recs`] mp_tac CL_mem_blockRecs >>
     simp [Abbr`rc`,Abbr`fired`,CL_blockConstants_def,MEM_APPEND]) >>
  simp [CL_StoredAs_def,CL_ConstantInfo_toConstantVal_def,Abbr`fired`,MAP_MAP_o,combinTheory.o_DEF,
        CL_RecRule_unfired_def] >> irule MAP_CONG >> simp [CL_RecRule_unfired_def]
QED

(* Lean: ConLeche.blockRecords_stored  Verify_IsModelRecords.lean:215 *)
Theorem CL_blockRecords_stored:
  !(nP:num) (block:CL_ConstantInfo list).
    CL_BlockRead nP block ==>
    (!(c:CL_ConstantInfo).
       MEM c block ==>
       (?(ci:CL_ConstantInfo).
          MEM ci (CL_declConstants (CL_Declaration_indDecl block nP)) /\ CL_StoredAs ci c))
Proof
  rw [CL_BlockRead_def] >>
  simp [CL_declConstants_def] >>
  drule CL_readBlock_inv >> simp [CL_BlockShapeOk_def] >> strip_tac >>
  qabbrev_tac `gs = CL_blockGroups (CL_BlockShape_memberNames p) (CL_BlockShape_lps p)
         p.nP (CL_BlockShape_k p) (MAP (\c. (FST c,SND (SND c))) cs)` >>
  `LENGTH gs = LENGTH cvTs` by simp [Abbr`gs`, CL_blockGroups_length] >>
  `MAP (\ms. ms.cvT) p.members = cvTs /\ MAP (\ms. ms.ctors) p.members = gs` by
    (qpat_x_assum `p.members = MAP _ _` (fn th => REWRITE_TAC [th]) >>
     mp_tac (Q.SPECL [`cvTs`,`nIdxs`,`gs`] CL_blockMembers_proj) >> simp []) >>
  qpat_x_assum `p.members = MAP _ _` kall_tac >>
  `MAP (\c. (FST c).name) (CL_BlockShape_allCtors p) = MAP (\c. (FST c).name) cs` by
    (qpat_x_assum `!a b c. CL_blockSplit block = SOME _ ==> _`
       (qspecl_then [`cvTs`,`cs`,`rs`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_blockSplit block = SOME _`
    (fn th => drule (MATCH_MP CL_mem_of_blockSplit th)) >>
  strip_tac
  >- (qpat_x_assum `c = CL_ConstantInfo_indInfo _ _` SUBST_ALL_TAC >>
      irule CL_records_former_stored >>
      `MAP (\ms. ms.declared) p.members = MAP (\ms. ms.cvT) p.members` by
        (irule MAP_CONG >> simp [] >> metis_tac [CL_readBlock_declared]) >>
      metis_tac [])
  >- (qpat_x_assum `c = CL_ConstantInfo_ctorInfo _ _ _ _` SUBST_ALL_TAC >>
      rename1 `MEM (cv,npar,nfield0) cs` >>
      `npar = p.nP` by (qpat_x_assum `!c. MEM c cs ==> _`
                            (qspec_then `(cv,npar,nfield0)` mp_tac) >> simp []) >>
      `MEM cv.name (MAP (\c. (FST c).name) (CL_BlockShape_allCtors p))` by
        (qpat_x_assum `MAP _ (CL_BlockShape_allCtors p) = MAP _ cs`
           (fn th => ONCE_REWRITE_TAC [th]) >>
         simp [MEM_MAP] >> qexists_tac `(cv,npar,nfield0)` >> simp []) >>
      `?ms cv0 nfield. MEM ms p.members /\ MEM (cv0,nfield) ms.ctors /\ cv.name = cv0.name` by
        (qpat_x_assum `MEM _ (MAP _ (CL_BlockShape_allCtors p))` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >>
         simp [CL_BlockShape_allCtors_def, MEM_FLAT, MEM_MAP, EXISTS_PROD] >> metis_tac []) >>
      `MEM ms.ctors gs` by
        (qpat_x_assum `MAP (\ms. ms.ctors) p.members = gs`
           (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
         simp [MEM_MAP] >> qexists_tac `ms` >> simp []) >>
      `MEM (cv0,nfield) (MAP (\c. (FST c,SND (SND c))) cs)` by
        (qspecl_then [`CL_BlockShape_memberNames p`, `CL_BlockShape_lps p`, `p.nP`,
           `CL_BlockShape_k p`, `MAP (\c. (FST c,SND (SND c))) cs`, `ms.ctors`] mp_tac
           CL_mem_blockGroups >> fs [Abbr`gs`]) >>
      `?np. MEM (cv0,np,nfield) cs` by
        (qpat_x_assum `MEM (cv0,nfield) (MAP _ cs)` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
         simp [MEM_MAP, EXISTS_PROD] >> metis_tac []) >>
      `ALL_DISTINCT (MAP (\c. (FST c).name) cs)` by metis_tac [] >>
      `(cv0,np,nfield) = (cv,npar,nfield0)` by
        (qpat_x_assum `ALL_DISTINCT (MAP _ cs)`
           (fn th => irule (MATCH_MP CL_inj_of_nodup_map th)) >> simp []) >>
      irule CL_records_ctor_stored >> fs [] >> metis_tac [])
  >- (qpat_x_assum `c = CL_ConstantInfo_recInfo _ _ _ _ _` SUBST_ALL_TAC >>
      irule CL_records_rec_stored >>
      qpat_x_assum `p.recs = MAP _ _` (fn th => ONCE_REWRITE_TAC [th]) >>
      simp [MEM_MAP] >> qexists_tac `(cv,mI,rP,isK,rules)` >> simp [])
QED

(* Lean: ConLeche.records_stored  Verify_IsModelRecords.lean:290 *)
Theorem CL_records_stored:
  !(d:CL_Declaration).
    (!(block:CL_ConstantInfo list) (nP:num). d = CL_Declaration_indDecl block nP ==> CL_BlockRead nP block) ==>
    (!(c:CL_ConstantInfo).
       MEM c (CL_Declaration_constants d) ==>
       (?(ci:CL_ConstantInfo). MEM ci (CL_declConstants d) /\ CL_StoredAs ci c))
Proof
  Cases_on `d` >> simp [CL_Declaration_constants_def] >-
    metis_tac [CL_declConstants_def, CL_StoredAs_refl] >-
    (rename1 `CL_usesSorry body` >> Cases_on `CL_usesSorry body` >>
     simp [CL_declConstants_def, CL_StoredAs_def, CL_ConstantInfo_toConstantVal_def]) >>
  TRY (simp [CL_declConstants_def, CL_StoredAs_refl] >> NO_TAC) >>
  metis_tac [CL_blockRecords_stored]
QED
