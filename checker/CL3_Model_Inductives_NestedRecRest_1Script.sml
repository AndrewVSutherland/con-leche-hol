Theory CL3_Model_Inductives_NestedRecRest_1
Ancestors
  sorting CLT_Prelude CLT3_Prelude CL_EvalLemmas
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_Name_1
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Cached_PushChain_1 CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3
  CL3_Verify_Cached_PushChain_4 CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_nestedRec_decimal_core:
  !fuel n ds. n < fuel ==>
    FOLDL (\a c. 10 * a + (CL_Char_toNat c - 48)) 0
      (CL_Nat_toDigitsCore 10 fuel n ds) =
    FOLDL (\a c. 10 * a + (CL_Char_toNat c - 48)) n ds
Proof
  Induct >> simp [CL_Nat_toDigitsCore_def] >> rpt strip_tac >>
  ‘n MOD 10 < 10’ by simp [] >>
  ‘CL_Char_toNat (CL_Nat_digitChar (n MOD 10)) = 48 + n MOD 10’ by
    (simp [CL_Nat_digitChar_def, CL_Char_toNat_ofNat] >> decide_tac) >>
  ‘n DIV 10 * 10 + n MOD 10 = n’ by
    (mp_tac (Q.SPEC ‘n’ (MATCH_MP (Q.SPEC ‘10’ DIVISION) (DECIDE “0 < (10:num)”))) >> simp []) >>
  Cases_on ‘n DIV 10 = 0’
  >- (fs [] >> metis_tac []) >>
  ‘n DIV 10 < n’ by (irule DIV_LESS >> fs [DIV_EQ_0]) >>
  ‘n DIV 10 < fuel’ by decide_tac >>
  simp [] >>
  qpat_x_assum ‘!n ds. _’ (qspecl_then [‘n DIV 10’, ‘CL_Nat_digitChar (n MOD 10) :: ds’] mp_tac) >>
  simp [] >> disch_then (fn th => rewrite_tac [th]) >>
  simp [] >> AP_THM_TAC >> AP_TERM_TAC >> metis_tac [MULT_COMM]
QED

Theorem CL_nestedRec_decimal_repr:
  !n. FOLDL (\a c. 10 * a + (CL_Char_toNat c - 48)) 0 (CL_Nat_repr n) = n
Proof
  simp [CL_Nat_repr_def, CL_Nat_toDigits_def, CL_nestedRec_decimal_core]
QED

(* Lean: ConLeche.auxRecStr_inj  Model_Inductives_NestedRecRest.lean:28 *)
Theorem CL_auxRecStr_inj:
  !(i:num) (j:num).
    I (CL_Str "rec_") ++ CL_Nat_repr (i + 1) = I (CL_Str "rec_") ++ CL_Nat_repr (j + 1) ==> i = j
Proof
  simp [] >> rpt strip_tac >>
  pop_assum (mp_tac o AP_TERM “FOLDL (\a c. 10 * a + (CL_Char_toNat c - 48)) 0”) >>
  simp [CL_nestedRec_decimal_repr]
QED

(* Lean: ConLeche.rec_ne_auxRecStr  Model_Inductives_NestedRecRest.lean:34 *)
Theorem CL_rec_ne_auxRecStr:
  !(i:num). CL_Str "rec" <> I (CL_Str "rec_") ++ CL_Nat_repr (i + 1)
Proof
  simp [] >> rpt strip_tac >>
  pop_assum (mp_tac o AP_TERM “LENGTH : CL_String -> num”) >>
  simp [CL_Str_def] >> decide_tac
QED

(* Lean: ConLeche.recAuxWant_nodup  Model_Inductives_NestedRecRest.lean:44 *)
Theorem CL_recAuxWant_nodup:
  !(q:CL_BlockShape). ALL_DISTINCT (CL_recAuxWant q)
Proof
  simp [CL_recAuxWant_def] >> gen_tac >> irule ALL_DISTINCT_MAP_INJ >>
  simp [all_distinct_count_list] >> rpt strip_tac >>
  irule CL_auxRecStr_inj >> fs [CL_Name_11]
QED

(* Lean: ConLeche.RecPinsF.nodup  Model_Inductives_NestedRecRest.lean:50 *)
Theorem CL_RecPinsF_nodup:
  !(q:CL_BlockShape).
    CL_RecPinsF q ==>
    ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
    ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) q.recs)
Proof
  rpt gen_tac >> simp [CL_RecPinsF_def, CL_BlockShape_memberNames_def, EVERY_MEM] >>
  strip_tac >> strip_tac >>
  qabbrev_tac ‘p = (<| members := q.members ;
    recs := FILTER (\(rc:CL_RecShape). rc.tgt < CL_BlockShape_k q) q.recs ;
    nP := q.nP ; elim := q.elim ; resSort := q.resSort ; large := q.large ;
    isProp := q.isProp |> : CL_BlockShape)’ >>
  ‘p.members = q.members /\
    p.recs = FILTER (\(rc:CL_RecShape). rc.tgt < CL_BlockShape_k q) q.recs’ by simp [Abbr ‘p’] >>
  ‘ALL_DISTINCT (MAP (\(rc:CL_RecShape). rc.cvR.name) p.recs)’ by
    (irule CL_Cached_blockRecNameSetOk_nodup >> simp []) >>
  ‘ALL_DISTINCT (CL_recAuxGot q)’ by
    (irule CL_Cached_nodup_of_covering >> qexists_tac ‘CL_recAuxWant q’ >>
     simp [CL_recAuxWant_nodup]) >>
  sg ‘!a. MEM a (MAP (\(rc:CL_RecShape). rc.cvR.name) p.recs) ==>
         ~MEM a (CL_recAuxGot q)’
  >- (rpt strip_tac >>
      qpat_x_assum ‘CL_blockRecNameSetOk p’
        (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_blockRecNameSetOk_def, LET_THM, EVERY_MEM]) >>
      sg ‘MEM a (MAP (\(ms:CL_MemberShape). CL_Name_str ms.cvT.name (CL_Str "rec")) p.members)’
      >- (qpat_x_assum ‘!n. MEM n (MAP (\(rc:CL_RecShape). rc.cvR.name) p.recs) ==> _’
            (match_mp_tac o Q.SPEC ‘a’) >> first_assum ACCEPT_TAC) >>
      sg ‘MEM a (CL_recAuxWant q)’
      >- (qpat_x_assum ‘!x. MEM x (CL_recAuxGot q) ==> _’
            (match_mp_tac o Q.SPEC ‘a’) >> first_assum ACCEPT_TAC) >>
      qpat_x_assum ‘MEM a (MAP (\(ms:CL_MemberShape). CL_Name_str ms.cvT.name (CL_Str "rec")) p.members)’
        (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
      qpat_x_assum ‘MEM a (CL_recAuxWant q)’
        (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_recAuxWant_def, MEM_MAP]) >>
      qpat_x_assum ‘a = CL_Name_str _ (CL_Str "rec")’ SUBST_ALL_TAC >>
      qpat_x_assum ‘CL_Name_str _ (CL_Str "rec") = CL_Name_str _ _’ mp_tac >>
      simp_tac (srw_ss()) [CL_Name_11, SIMP_RULE (srw_ss()) [] CL_rec_ne_auxRecStr]) >>
  ‘PERM (MAP (\(rc:CL_RecShape). rc.cvR.name) p.recs ++ CL_recAuxGot q)
        (MAP (\(rc:CL_RecShape). rc.cvR.name) q.recs)’ by
    (asm_rewrite_tac [CL_recAuxGot_def, GSYM MAP_APPEND] >> irule PERM_MAP >>
     ONCE_REWRITE_TAC [PERM_SYM] >> irule PERM_SPLIT_IF >> simp_tac (srw_ss()) [EVERY_MEM]) >>
  qpat_x_assum ‘PERM _ _’ (match_mp_tac o iffLR o MATCH_MP ALL_DISTINCT_PERM) >>
  rewrite_tac [ALL_DISTINCT_APPEND] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
