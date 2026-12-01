Theory CL3_Verify_Inductives_GenRecScoped_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CL_Kernel_ExprOps_1
  CL3_Verify_ExceptBind_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_ClassRead_1
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27
  CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30
  CL3_Verify_Cached_GenRecC_31 CL3_Verify_Cached_GenRecC_32 CL3_Verify_Cached_GenRecC_33
  CL3_Verify_Cached_GenRecC_34 CL3_Verify_Cached_GenRecC_35 CL3_Verify_Cached_GenRecC_36
  CL3_Verify_Cached_GenRecC_37
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.except_mapM_getElem?  Verify_Inductives_GenRecScoped.lean:63 *)
Theorem CL_except_mapM_getElemQ:
  !(f:'alpha -> ('eps, 'beta) CL_Except) (l:'alpha list) (l':'beta list).
    CL_List_mapM_exc f l = CL_Except_ok l' ==>
    LENGTH l' = LENGTH l /\
    (!(i:num) (a:'alpha). oEL i l = SOME a ==> (?(b:'beta). oEL i l' = SOME b /\ f a = CL_Except_ok b))
Proof
  gen_tac >> Induct_on `l` >>
  simp [CL_List_mapM_exc_def, CL_Except_bind_ok, oEL_def] >>
  rpt gen_tac >> strip_tac >> gvs [] >>
  simp [] >>
  Cases >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.targetMajorNfs_sub  Verify_Inductives_GenRecScoped.lean:84 *)
Theorem CL_targetMajorNfs_sub:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (ctors:(CL_ConstantVal # num) list) (tbl:CL_NestCtorNf list) (nfs:CL_NestCtorNf list).
    CL_targetMajorNfs_CheckM ops env p formerTys pfvs us ds ctors tbl = CL_Except_ok nfs ==>
    (!(e:CL_NestCtorNf). MEM e nfs ==> MEM e tbl)
Proof
  ntac 8 gen_tac >> Induct_on `tbl` >>
  simp [CL_targetMajorNfs_CheckM_def, CL_Except_bind_ok] >>
  rpt gen_tac >> strip_tac >> gvs [] >>
  gvs [AllCaseEqs(), CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.ClassRead.motPosOf  Verify_Inductives_GenRecScoped.lean:116 *)
Definition CL_ClassRead_motPosOf_def:
  (CL_ClassRead_motPosOf : CL_ClassSlot list -> num list) (slots:CL_ClassSlot list) =
    FILTER (\(s:num). case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
      (COUNT_LIST (LENGTH slots))
End

(* Lean: ConLeche.ClassRead.motiveSlot_eq  Verify_Inductives_GenRecScoped.lean:121 *)
Theorem CL_ClassRead_motiveSlot_eq:
  !(slots:CL_ClassSlot list) (c:num).
    CL_ClassRead_motiveSlot (<| slots := slots ; recCls := [] |> : CL_ClassRead) c =
      oEL c (CL_ClassRead_motPosOf slots)
Proof
  simp [CL_ClassRead_motiveSlot_def, CL_ClassRead_motPosOf_def]
QED

Theorem GenRecScoped_oEL_append:
  oEL i (xs ++ ys) =
  if i < LENGTH xs then oEL i xs else oEL (i - LENGTH xs) ys
Proof
  rw [oEL_THM, EL_APPEND_EQN] >> gvs [EL_APPEND_EQN] >> decide_tac
QED

Theorem GenRecScoped_filter_cong:
  !xs P Q. (!x. MEM x xs ==> (P x = Q x)) ==> FILTER P xs = FILTER Q xs
Proof
  Induct >> simp [] >> rpt strip_tac >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.ClassRead.motPosOf_append  Verify_Inductives_GenRecScoped.lean:124 *)
Theorem CL_ClassRead_motPosOf_append:
  !(A:CL_ClassSlot list) (B:CL_ClassSlot list).
    CL_ClassRead_motPosOf (A ++ B) =
      CL_ClassRead_motPosOf A ++ MAP (\(x:num). LENGTH A + x) (CL_ClassRead_motPosOf B)
Proof
  rpt gen_tac >>
  simp [CL_ClassRead_motPosOf_def, COUNT_LIST_ADD, FILTER_APPEND,
        FILTER_MAP, combinTheory.o_DEF, ADD_COMM] >>
  BINOP_TAC >> TRY (AP_TERM_TAC) >> irule GenRecScoped_filter_cong >>
  rw [MEM_COUNT_LIST, GenRecScoped_oEL_append]
QED

(* Lean: ConLeche.ClassRead.motPosOf_lt  Verify_Inductives_GenRecScoped.lean:141 *)
Theorem CL_ClassRead_motPosOf_lt:
  !(slots:CL_ClassSlot list) (v:num). MEM v (CL_ClassRead_motPosOf slots) ==> v < LENGTH slots
Proof
  simp [CL_ClassRead_motPosOf_def, MEM_FILTER, MEM_COUNT_LIST]
QED

(* Lean: ConLeche.ClassRead.motiveSlot_of_lt  Verify_Inductives_GenRecScoped.lean:146 *)
Theorem CL_ClassRead_motiveSlot_of_lt:
  !(slots:CL_ClassSlot list) (s:num) (c:num).
    c < LENGTH (CL_ClassRead_motPosOf (TAKE s slots)) ==>
    (?(s':num).
       s' < s /\ CL_ClassRead_motiveSlot (<| slots := slots ; recCls := [] |> : CL_ClassRead) c = SOME s')
Proof
  rw [CL_ClassRead_motiveSlot_eq] >>
  qexists_tac `EL c (CL_ClassRead_motPosOf (TAKE s slots))` >> conj_tac
  >- (`EL c (CL_ClassRead_motPosOf (TAKE s slots)) < LENGTH (TAKE s slots)` suffices_by
        (rw [LENGTH_TAKE_EQ] >> decide_tac) >>
      irule CL_ClassRead_motPosOf_lt >> simp [EL_MEM]) >>
  ASSUME_TAC (AP_TERM ``CL_ClassRead_motPosOf`` (Q.ISPECL [`s:num`,`slots:CL_ClassSlot list`] TAKE_DROP)) >>
  pop_assum (SUBST1_TAC o SYM) >>
  simp [CL_ClassRead_motPosOf_append, GenRecScoped_oEL_append, oEL_THM, EL_APPEND_EQN]
QED

Theorem GenRecScoped_findIdxQ_bound:
  !xs P i j. CL_List_findIdxQ_go P xs i = SOME j ==> j < i + LENGTH xs
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [] >> strip_tac >>
  first_x_assum (drule_then mp_tac) >> decide_tac
QED

(* Lean: ConLeche.classOfMotiveVar_lt  Verify_Inductives_GenRecScoped.lean:159 *)
Theorem CL_classOfMotiveVar_lt:
  !(nP:num) (motPos:num list) (p:num) (c:num).
    CL_classOfMotiveVar nP motPos p = SOME c ==> c < LENGTH motPos
Proof
  rw [CL_classOfMotiveVar_def, CL_List_findIdxQ_def] >>
  drule GenRecScoped_findIdxQ_bound >> simp []
QED

Theorem GenRecScoped_filterMap_mem:
  !xs f b. MEM b (CL_List_filterMap f xs) ==> ?a. MEM a xs /\ f a = SOME b
Proof
  Induct >> simp [CL_List_filterMap_def] >> rpt gen_tac >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.classReadMinor_cls  Verify_Inductives_GenRecScoped.lean:166 *)
Theorem CL_classReadMinor_cls:
  !(np:num) (motPos:num list) (d:num) (dom:CL_Expr) (c:num) (CC:CL_Name) (ihs:(num # num) list).
    CL_classReadMinor np motPos d dom = SOME (CL_ClassSlot_minor c CC ihs) ==>
    c < LENGTH motPos /\ (!(q:num # num). MEM q ihs ==> SND q < LENGTH motPos)
Proof
  rpt gen_tac >> simp [CL_classReadMinor_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >> strip_tac >> gvs [] >>
  conj_tac >- metis_tac [CL_classOfMotiveVar_lt] >>
  rpt strip_tac >> drule GenRecScoped_filterMap_mem >>
  simp [] >> strip_tac >>
  qpat_x_assum `_ = SOME q` mp_tac >>
  rpt ((BasicProvers.TOP_CASE_TAC ORELSE IF_CASES_TAC) >> fs []) >> rw [] >>
  simp [] >> metis_tac [CL_classOfMotiveVar_lt]
QED

Theorem GenRecScoped_count_list_one:
  COUNT_LIST 1 = [0]
Proof
  ONCE_REWRITE_TAC [ONE] >> simp [COUNT_LIST_def]
QED

(* Lean: ConLeche.ClassRead.motPosOf_snoc_minor  Verify_Inductives_GenRecScoped.lean:200 *)
Theorem CL_ClassRead_motPosOf_snoc_minor:
  !(pre:CL_ClassSlot list) (c:num) (CC:CL_Name) (ihs:(num # num) list).
    CL_ClassRead_motPosOf (pre ++ [CL_ClassSlot_minor c CC ihs]) = CL_ClassRead_motPosOf pre
Proof
  simp [CL_ClassRead_motPosOf_append] >>
  simp [CL_ClassRead_motPosOf_def, GenRecScoped_count_list_one, oEL_def]
QED

(* Lean: ConLeche.ClassRead.motPosOf_snoc_motive  Verify_Inductives_GenRecScoped.lean:205 *)
Theorem CL_ClassRead_motPosOf_snoc_motive:
  !(pre:CL_ClassSlot list) (k:CL_ClassKey).
    CL_ClassRead_motPosOf (pre ++ [CL_ClassSlot_motive k]) = CL_ClassRead_motPosOf pre ++ [LENGTH pre]
Proof
  simp [CL_ClassRead_motPosOf_append] >>
  simp [CL_ClassRead_motPosOf_def, GenRecScoped_count_list_one, oEL_def]
QED

Theorem GenRecScoped_append_singleton:
  (pre ++ [slot]) ++ xs = pre ++ (slot :: xs)
Proof
  Induct_on `pre` >> simp [APPEND]
QED

Theorem GenRecScoped_slots_cons:
  (!c CC ihs. CL_classReadMinor np (CL_ClassRead_motPosOf pre)
                 (np + LENGTH pre) dom = SOME slot \/
              slot <> CL_ClassSlot_minor c CC ihs) /\
  (!j c CC ihs. oEL j rest = SOME (CL_ClassSlot_minor c CC ihs) ==>
     c < LENGTH (CL_ClassRead_motPosOf ((pre ++ [slot]) ++ TAKE j rest)) /\
     !q. MEM q ihs ==> SND q < LENGTH (CL_ClassRead_motPosOf ((pre ++ [slot]) ++ TAKE j rest))) ==>
  !j c CC ihs. oEL j (slot :: rest) = SOME (CL_ClassSlot_minor c CC ihs) ==>
     c < LENGTH (CL_ClassRead_motPosOf (pre ++ TAKE j (slot :: rest))) /\
     !q. MEM q ihs ==> SND q < LENGTH (CL_ClassRead_motPosOf (pre ++ TAKE j (slot :: rest)))
Proof
  strip_tac >> Cases
  >- (simp [oEL_def, TAKE_def] >> rpt gen_tac >> disch_tac >>
      qpat_x_assum `!c CC ihs. _ \/ _`
        (qspecl_then [`c`,`CC`,`ihs`] mp_tac) >>
      ASM_REWRITE_TAC [] >>
      disch_then (mp_tac o MATCH_MP CL_classReadMinor_cls) >> simp []) >>
  fs [oEL_def, TAKE_def] >> rpt gen_tac >> disch_tac >>
  qpat_x_assum `!j c CC ihs. oEL j _ = _ ==> _` (drule_then mp_tac) >>
  PURE_REWRITE_TAC [GenRecScoped_append_singleton] >> simp []
QED

Theorem GenRecScoped_minor_shape:
  CL_classReadMinor np motPos d dom = SOME slot ==>
  ?c CC ihs. slot = CL_ClassSlot_minor c CC ihs
Proof
  simp [CL_classReadMinor_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >> metis_tac []
QED

Theorem GenRecScoped_slots_step:
  CL_classReadSlots nPc np (SUC n) (CL_ClassRead_motPosOf pre)
    (np + LENGTH pre) body = SOME rest ==>
  ?slot tail dom b.
    rest = slot :: tail /\
    (!c CC ihs. CL_classReadMinor np (CL_ClassRead_motPosOf pre)
                   (np + LENGTH pre) dom = SOME slot \/
                slot <> CL_ClassSlot_minor c CC ihs) /\
    CL_classReadSlots nPc np n (CL_ClassRead_motPosOf (pre ++ [slot]))
      (np + LENGTH (pre ++ [slot]))
      (CL_Expr_instantiate1 b (CL_Expr_fvar (np + LENGTH pre) dom) 0) = SOME tail
Proof
  Cases_on `body` >> simp [Once CL_classReadSlots_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >> strip_tac >> gvs [] >>
  TRY (drule GenRecScoped_minor_shape >> strip_tac >> gvs []) >>
  fs [CL_ClassRead_motPosOf_snoc_minor, CL_ClassRead_motPosOf_snoc_motive,
      GSYM ADD1, ADD_CLAUSES] >>
  metis_tac []
QED

(* Lean: ConLeche.classReadSlots_order  Verify_Inductives_GenRecScoped.lean:209 *)
Theorem CL_classReadSlots_order:
  !(nPc:CL_Name -> num) (np:num) (n:num) (pre:CL_ClassSlot list) (body:CL_Expr) (rest:CL_ClassSlot list).
    CL_classReadSlots nPc np n (CL_ClassRead_motPosOf pre) (np + LENGTH pre) body = SOME rest ==>
    (!(j:num) (c:num) (CC:CL_Name) (ihs:(num # num) list).
       oEL j rest = SOME (CL_ClassSlot_minor c CC ihs) ==>
       c < LENGTH (CL_ClassRead_motPosOf (pre ++ TAKE j rest)) /\
       (!(q:num # num). MEM q ihs ==> SND q < LENGTH (CL_ClassRead_motPosOf (pre ++ TAKE j rest))))
Proof
  ntac 2 gen_tac >> Induct_on `n`
  >- simp [Once CL_classReadSlots_def, oEL_def] >>
  rpt gen_tac >> disch_tac >>
  drule GenRecScoped_slots_step >> strip_tac >>
  qpat_x_assum `_ = _ :: _` SUBST_ALL_TAC >>
  qpat_x_assum `!p b r. CL_classReadSlots _ _ _ _ _ _ = _ ==> _`
    (drule_then assume_tac) >>
  qpat_x_assum `!j c CC ihs. oEL j _ = _ ==> _` (fn tail_th =>
    qpat_x_assum `!c CC ihs. _ \/ _` (fn head_th =>
      ACCEPT_TAC (MATCH_MP GenRecScoped_slots_cons (CONJ head_th tail_th))))
QED

(* Lean: ConLeche.classRead_order  Verify_Inductives_GenRecScoped.lean:274 *)
Theorem CL_classRead_order:
  !(nP:num) (nPc:CL_Name -> num) (recs:CL_RecShape list) (rd:CL_ClassRead).
    CL_classRead nP nPc recs = SOME rd ==>
    (!(s:num) (c:num) (CC:CL_Name) (ihs:(num # num) list).
       oEL s rd.slots = SOME (CL_ClassSlot_minor c CC ihs) ==>
       (?(s':num).
          s' < s /\
          CL_ClassRead_motiveSlot (<| slots := rd.slots ; recCls := [] |> : CL_ClassRead) c = SOME s') /\
       (!(q:num # num).
          MEM q ihs ==>
          (?(s':num).
             s' < s /\
             CL_ClassRead_motiveSlot (<| slots := rd.slots ; recCls := [] |> : CL_ClassRead) (SND q) =
               SOME s')))
Proof
  rpt gen_tac >> simp [CL_classRead_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >> strip_tac >> gvs [] >>
  drule (SIMP_RULE (srw_ss()) [SIMP_CONV (srw_ss()) [CL_ClassRead_motPosOf_def, COUNT_LIST_def] ``CL_ClassRead_motPosOf []``]
      (Q.SPECL [`nPc`,`nP`,`n`,`[]`] CL_classReadSlots_order)) >>
  metis_tac [CL_ClassRead_motiveSlot_of_lt]
QED
