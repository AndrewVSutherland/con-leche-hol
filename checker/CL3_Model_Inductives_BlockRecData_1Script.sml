Theory CL3_Model_Inductives_BlockRecData_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CL_Verify_Denote_VClosed_1 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.bvarsBelow_projChainAV  Model_Inductives_BlockRecData.lean:61 *)
Theorem CL_Model_bvarsBelow_projChainAV:
  !(i:num) (e:CL_Term_Term) (n:num).
    CL_Term_Term_bvarsBelow n e ==> CL_Term_Term_bvarsBelow n (CL_Semantics_projChainAV i e)
Proof
  Induct >> simp [CL_Semantics_projChainAV_def, CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Model.bvarsBelow_andAV  Model_Inductives_BlockRecData.lean:67 *)
Theorem CL_Model_bvarsBelow_andAV:
  !(P:CL_Term_Term) (Q:CL_Term_Term) (n:num).
    CL_Term_Term_bvarsBelow n P ==>
    CL_Term_Term_bvarsBelow n Q ==>
    CL_Term_Term_bvarsBelow n (CL_Semantics_andAV P Q)
Proof
  simp [CL_Semantics_andAV_def, CL_Term_Term_mkAppN_def,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_VExprAux_bvarsBelow_liftN]
QED

(* Lean: ConLeche.Model.bvarsBelow_andChainAV  Model_Inductives_BlockRecData.lean:74 *)
Theorem CL_Model_bvarsBelow_andChainAV:
  !(eqs:CL_Term_Term list) (n:num).
    (!(e:CL_Term_Term). MEM e eqs ==> CL_Term_Term_bvarsBelow n e) ==>
    CL_Term_Term_bvarsBelow n (CL_Semantics_andChainAV eqs)
Proof
  Induct >> simp [CL_Semantics_andChainAV_def, CL_Term_Term_bvarsBelow_def] >>
  metis_tac [CL_Model_bvarsBelow_andAV]
QED

(* Lean: ConLeche.Model.bvarsBelow_sigAV  Model_Inductives_BlockRecData.lean:81 *)
Theorem CL_Model_bvarsBelow_sigAV:
  !(s:num) (v:num) (TT:CL_Term_Term) (rest:CL_Term_Term) (n:num).
    CL_Term_Term_bvarsBelow n TT ==>
    CL_Term_Term_bvarsBelow (n + 1) rest ==>
    CL_Term_Term_bvarsBelow n (CL_Semantics_sigAV s v TT rest)
Proof
  simp [CL_Semantics_sigAV_def, CL_Term_Term_mkAppN_def,
        CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Model.bvarsBelow_sigChainAV  Model_Inductives_BlockRecData.lean:86 *)
Theorem CL_Model_bvarsBelow_sigChainAV:
  !(s:num) (Q:CL_Term_Term) (Ts:CL_Term_Term list) (n:num).
    (!(TT:CL_Term_Term). MEM TT Ts ==> CL_Term_Term_Closed TT) ==>
    CL_Term_Term_bvarsBelow (n + LENGTH Ts) Q ==>
    CL_Term_Term_bvarsBelow n (CL_Semantics_sigChainAV s Ts Q)
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_Semantics_sigChainAV_def, DISJ_IMP_THM] >>
  rpt strip_tac >> irule CL_Model_bvarsBelow_sigAV >> conj_tac
  >~ [`CL_Term_Term_bvarsBelow (n + 1) (CL_Semantics_sigChainAV _ _ _)`] >-
    (first_x_assum irule >> fs [GSYM ADD1, ADD_CLAUSES]) >>
  metis_tac [CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_mono, ZERO_LESS_EQ]
QED

(* Lean: ConLeche.Model.closed_blockTsAV  Model_Inductives_BlockRecData.lean:105 *)
Theorem CL_Model_closed_blockTsAV:
  !(KK:num) (RecTy:num -> CL_Term_Term).
    (!(c:num). c < KK ==> CL_Term_Term_Closed (RecTy c)) ==>
    (!(TT:CL_Term_Term). MEM TT (CL_Semantics_blockTsAV KK RecTy) ==> CL_Term_Term_Closed TT)
Proof
  simp [CL_Semantics_blockTsAV_def, MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  rpt strip_tac >>
  `CL_Term_Term_bvarsBelow 0 (RecTy mm)` by metis_tac [CL_Term_Term_Closed_def] >>
  fs [CL_Term_Term_Closed_def, CL_Term_Term_liftN_eq_self]
QED

(* Lean: ConLeche.Model.closed_blockRecAV  Model_Inductives_BlockRecData.lean:116 *)
Theorem CL_Model_closed_blockRecAV:
  !(s:num) (KK:num) (RecTy:num -> CL_Term_Term) (eqs:CL_Term_Term list) (c:num).
    (!(c':num). c' < KK ==> CL_Term_Term_Closed (RecTy c')) ==>
    (!(e:CL_Term_Term). MEM e eqs ==> CL_Term_Term_bvarsBelow KK e) ==>
    CL_Term_Term_Closed (CL_Semantics_blockRecAV s KK RecTy eqs c)
Proof
  rpt gen_tac >> ntac 2 disch_tac >>
  simp [CL_Term_Term_Closed_def, CL_Semantics_blockRecAV_def, CL_Semantics_blockRecAVI_def] >>
  irule CL_Model_bvarsBelow_projChainAV >>
  simp [CL_Semantics_selChainAV_def, CL_Term_Term_mkAppN_def, CL_Term_Term_bvarsBelow_def] >>
  irule CL_Model_bvarsBelow_sigChainAV >>
  simp [CL_Semantics_blockTsAV_length] >>
  metis_tac [CL_Model_closed_blockTsAV, CL_Model_bvarsBelow_andChainAV]
QED

(* Lean: ConLeche.Model.blockRecAV_congr  Model_Inductives_BlockRecData.lean:134 *)
Theorem CL_Model_blockRecAV_congr:
  !(s1:num) (s2:num) (KK:num) (RecTy1:num -> CL_Term_Term) (RecTy2:num -> CL_Term_Term) (eqs1:CL_Term_Term list) (eqs2:CL_Term_Term list) (c:num).
    s1 = s2 ==>
    (!(c':num). c' < KK ==> RecTy1 c' = RecTy2 c') ==>
    eqs1 = eqs2 ==>
    CL_Semantics_blockRecAV s1 KK RecTy1 eqs1 c = CL_Semantics_blockRecAV s2 KK RecTy2 eqs2 c
Proof
  rw [CL_Semantics_blockRecAV_def, CL_Semantics_blockRecAVI_def] >>
  `CL_Semantics_blockTsAV KK RecTy1 = CL_Semantics_blockTsAV KK RecTy2` suffices_by simp [] >>
  simp [CL_Semantics_blockTsAV_def, MAP_EQ_f, MEM_COUNT_LIST]
QED

(* Lean: ConLeche.Model.bvarsBelow_inst  Model_Inductives_BlockRecData.lean:160 *)
Theorem CL_Model_bvarsBelow_inst:
  !(m:num) (a:CL_Term_Term).
    CL_Term_Term_bvarsBelow m a ==>
    (!(v:CL_Term_Term) (k:num).
       CL_Term_Term_bvarsBelow (m + k + 1) v ==> CL_Term_Term_bvarsBelow (m + k) (CL_Term_Term_inst v a k))
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_Term_Term_inst_def, CL_Term_Term_bvarsBelow_def, GSYM ADD1, ADD_CLAUSES] >>
  rpt strip_tac >>
  rpt (qpat_x_assum `!j:num. _` (fn th =>
    map_every assume_tac [Q.SPEC `k` th, Q.SPEC `SUC k` th])) >>
  fs [GSYM ADD1, ADD_CLAUSES] >> IF_CASES_TAC >> simp [CL_Term_Term_bvarsBelow_def]
  >> IF_CASES_TAC >> simp [CL_Term_Term_bvarsBelow_def] >> TRY decide_tac >>
  metis_tac [CL_Semantics_VExprAux_bvarsBelow_liftN, ADD_COMM]
QED

(* Lean: ConLeche.Model.bvarsBelow_instsAV  Model_Inductives_BlockRecData.lean:204 *)
Theorem CL_Model_bvarsBelow_instsAV:
  !(m:num) (vs:CL_Term_Term list) (d:num) (e:CL_Term_Term).
    CL_Term_Term_bvarsBelow (m + d + LENGTH vs) e ==>
    (!(v:CL_Term_Term). MEM v vs ==> CL_Term_Term_bvarsBelow m v) ==>
    CL_Term_Term_bvarsBelow (m + d) (CL_Semantics_instsAV d vs e)
Proof
  gen_tac >> Induct >> simp [CL_Semantics_instsAV_def, DISJ_IMP_THM] >> rpt strip_tac >>
  `CL_Term_Term_bvarsBelow (m + d) (CL_Term_Term_liftN d h 0)` by
    metis_tac [CL_Semantics_VExprAux_bvarsBelow_liftN] >>
  qpat_x_assum `CL_Term_Term_bvarsBelow (m + d) (CL_Term_Term_liftN d h 0)`
    (mp_tac o Q.SPECL [`CL_Semantics_instsAV (d + 1) vs e`, `0`] o
      MATCH_MP CL_Model_bvarsBelow_inst) >>
  simp [] >> disch_then irule >>
  qpat_x_assum `!d e. _` (mp_tac o Q.SPECL [`d + 1`, `e`]) >>
  fs [GSYM ADD1, ADD_CLAUSES] >> metis_tac []
QED

(* Lean: ConLeche.Model.bvarsBelow_prefVarsAV  Model_Inductives_BlockRecData.lean:224 *)
Theorem CL_Model_bvarsBelow_prefVarsAV:
  !(rP:num) (nF:num) (n:num).
    rP + nF <= n ==>
    (!(e:CL_Term_Term). MEM e (CL_Semantics_prefVarsAV rP nF) ==> CL_Term_Term_bvarsBelow n e)
Proof
  simp [CL_Semantics_prefVarsAV_def, MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS,
        CL_Term_Term_bvarsBelow_def] >> decide_tac
QED

(* Lean: ConLeche.Model.bvarsBelow_liftN_add  Model_Inductives_BlockRecData.lean:233 *)
Theorem CL_Model_bvarsBelow_liftN_add:
  !(KK:num) (m:num) (n:num) (e:CL_Term_Term).
    CL_Term_Term_bvarsBelow m e ==>
    m + KK <= n ==>
    (!(k:num). CL_Term_Term_bvarsBelow n (CL_Term_Term_liftN KK e k))
Proof
  metis_tac [CL_Term_Term_bvarsBelow_mono, CL_Semantics_VExprAux_bvarsBelow_liftN]
QED

(* Lean: ConLeche.Model.bvarsBelow_iotaEqAV  Model_Inductives_BlockRecData.lean:239 *)
Theorem CL_Model_bvarsBelow_iotaEqAV:
  !(KK:num) (c:num) (rP:num) (nF:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (ihs:CL_Term_Term list) (mk:CL_Term_Term) (Rb:CL_Term_Term).
    c < KK ==>
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    CL_Semantics_DomsBelow KK pdoms ==>
    CL_Semantics_DomsBelow (KK + rP) fdoms ==>
    (!(e:CL_Term_Term). MEM e es ==> CL_Term_Term_bvarsBelow (KK + rP + nF) e) ==>
    CL_Term_Term_bvarsBelow (KK + rP + nF) mk ==>
    (!(v:CL_Term_Term). MEM v ihs ==> CL_Term_Term_bvarsBelow (KK + rP + nF) v) ==>
    CL_Term_Term_bvarsBelow (KK + rP + nF + LENGTH ihs) Rb ==>
    CL_Term_Term_bvarsBelow KK (CL_Semantics_iotaEqAV KK c pdoms fdoms es mk ihs Rb)
Proof
  rw [CL_Semantics_iotaEqAV_def] >> irule CL_Semantics_mkPisAV_below_of >>
  conj_tac
  >~ [`CL_Semantics_DomsBelow _ (_ ++ _)`] >-
    metis_tac [CL_Semantics_domsBelow_append] >>
  simp [LENGTH_APPEND, CL_Term_Term_bvarsBelow_def] >> conj_tac
  >- (irule CL_Semantics_VExprAux_bvarsBelow_mkAppN >>
      simp [CL_Term_Term_bvarsBelow_def, MEM_APPEND, DISJ_IMP_THM] >>
      rpt conj_tac >> TRY decide_tac >>
      mp_tac (Q.SPECL [`LENGTH (pdoms:CL_Term_Term list)`, `LENGTH (fdoms:CL_Term_Term list)`,
        `KK + LENGTH (pdoms:CL_Term_Term list) + LENGTH (fdoms:CL_Term_Term list)`] CL_Model_bvarsBelow_prefVarsAV) >>
      simp []) >>
  mp_tac (Q.SPECL [`KK + LENGTH (pdoms:CL_Term_Term list) + LENGTH (fdoms:CL_Term_Term list)`, `ihs`, `0`, `Rb`] CL_Model_bvarsBelow_instsAV) >>
  simp [] >> disch_then irule >>
  `KK + (LENGTH fdoms + (LENGTH ihs + LENGTH pdoms)) =
    KK + (LENGTH fdoms + (LENGTH pdoms + LENGTH ihs))` by decide_tac >>
  asm_rewrite_tac []
QED
