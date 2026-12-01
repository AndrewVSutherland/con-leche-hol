Theory CL3_SetModel_Access_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair inftree
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Sep_1 CL3_SetModel_Iter_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Derive_Pair_1 CL3_SetTheory_Core_1 CL3_SetModel_Access_1
  CL3_SetModel_Access_2 CL3_SetModel_Access_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.AccIter.stage  SetModel_Access.lean:111 *)
Definition CL_SetTheory_AccIter_stage_def:
  (CL_SetTheory_AccIter_stage : 'V CL_SetTheory_ops -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> 'V -> 'V CL_SetTheory_BT -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V)
    (A:'V) =
    CL_SetTheory_BT_rec (CL_SetTheory_AccIter_emptyTup L Is)
      (\(f:'V -> 'V CL_SetTheory_BT) (r:'V -> num -> 'V). Phi (CL_SetTheory_AccIter_unionTup L Is A r))
End

(* Aux: Lean's equations of `stage` *)
Theorem CL_SetTheory_AccIter_stage_leaf:
  CL_SetTheory_AccIter_stage L Is Phi A CL_SetTheory_BT_leaf = CL_SetTheory_AccIter_emptyTup L Is
Proof
  simp [CL_SetTheory_AccIter_stage_def, CL_SetTheory_BT_rec_leaf]
QED

Theorem CL_SetTheory_AccIter_stage_node:
  CL_SetTheory_AccIter_stage L Is Phi A (CL_SetTheory_BT_node f) =
  Phi (CL_SetTheory_AccIter_unionTup L Is A (\(a:'V). CL_SetTheory_AccIter_stage L Is Phi A (f a)))
Proof
  simp [CL_SetTheory_AccIter_stage_def, CL_SetTheory_BT_rec_node]
QED

(* Lean: ConLeche.SetTheory.AccIter.code  SetModel_Access.lean:116 *)
Definition CL_SetTheory_AccIter_code_def:
  (CL_SetTheory_AccIter_code : 'V CL_SetTheory_ops -> 'V -> 'V CL_SetTheory_BT -> 'V) (L:'V CL_SetTheory_ops)
    (A:'V) =
    CL_SetTheory_BT_rec (CL_SetTheory_empty L)
      (\(f:'V -> 'V CL_SetTheory_BT) (r:'V -> 'V).
         CL_SetTheory_binUnion L (CL_SetTheory_unitSet L)
           (L.sUnion (L.image (\(a:'V). L.image (CL_SetTheory_kpair L a) (r a)) A)))
End

(* Aux: Lean's equations of `code` *)
Theorem CL_SetTheory_AccIter_code_leaf:
  CL_SetTheory_AccIter_code L A CL_SetTheory_BT_leaf = CL_SetTheory_empty L
Proof
  simp [CL_SetTheory_AccIter_code_def, CL_SetTheory_BT_rec_leaf]
QED

Theorem CL_SetTheory_AccIter_code_node:
  CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f) =
  CL_SetTheory_binUnion L (CL_SetTheory_unitSet L)
    (L.sUnion (L.image (\(a:'V). L.image (CL_SetTheory_kpair L a) (CL_SetTheory_AccIter_code L A (f a))) A))
Proof
  simp [CL_SetTheory_AccIter_code_def, CL_SetTheory_BT_rec_node]
QED

(* Lean: ConLeche.SetTheory.AccIter.pick  SetModel_Access.lean:121 *)
Definition CL_SetTheory_AccIter_pick_def:
  (CL_SetTheory_AccIter_pick : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V CL_SetTheory_BT) (L:'V CL_SetTheory_ops)
    (A:'V)
    (c:'V) =
    if ?(T:'V CL_SetTheory_BT). CL_SetTheory_AccIter_code L A T = c then
      @(T:'V CL_SetTheory_BT). CL_SetTheory_AccIter_code L A T = c
    else CL_SetTheory_BT_leaf
End

(* Lean: ConLeche.SetTheory.AccIter.limTup  SetModel_Access.lean:125 *)
Definition CL_SetTheory_AccIter_limTup_def:
  (CL_SetTheory_AccIter_limTup : 'V CL_SetTheory_ops -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> 'V -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V)
    (A:'V)
    (m:num) =
    CL_SetTheory_famOf L
      (\(i:'V).
         L.sUnion
           (L.image
              (\(c:'V). CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A (CL_SetTheory_AccIter_pick L A c) m) i)
              (L.power (CL_SetTheory_accPaths L A))))
      (Is m)
End

Theorem AccIter_exists_image[local]:
  (?y. (?a. P a /\ y = FF a) /\ Q y) <=> ?a. P a /\ Q (FF a)
Proof
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.AccIter.mem_code_node  SetModel_Access.lean:132 *)
Theorem CL_SetTheory_AccIter_mem_code_node:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V -> 'V CL_SetTheory_BT) (p:'V).
       L.Mem p (CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f)) <=>
       p = CL_SetTheory_pt L \/
       (?(a:'V).
          L.Mem a A /\
          (?(q:'V). L.Mem q (CL_SetTheory_AccIter_code L A (f a)) /\ p = CL_SetTheory_kpair L a q)))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_AccIter_code_node, CL_SetTheory_mem_binUnion,
        CL_SetTheory_mem_unitSet_iff] >>
  pop_assum (fn th =>
    let val laws = CONJUNCTS (REWRITE_RULE [CL_SetTheory_def] th)
    in simp [List.nth (laws,2), List.nth (laws,5), AccIter_exists_image] end)
QED

(* Lean: ConLeche.SetTheory.AccIter.code_sub  SetModel_Access.lean:146 *)
Theorem CL_SetTheory_AccIter_code_sub:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (T:'V CL_SetTheory_BT).
       CL_SetTheory_Subset L (CL_SetTheory_AccIter_code L A T) (CL_SetTheory_accPaths L A))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  ho_match_mp_tac inftree_ind >>
  simp [CL_SetTheory_AccIter_code_leaf, CL_SetTheory_empty_subset] >>
  rw [CL_SetTheory_Subset_def, CL_SetTheory_AccIter_mem_code_node] >>
  metis_tac [CL_SetTheory_pt_mem_accPaths, CL_SetTheory_kpair_mem_accPaths]
QED

Theorem AccIter_code_leaf_ne_node[local]:
  CL_SetTheory L ==>
  CL_SetTheory_AccIter_code L A CL_SetTheory_BT_leaf <>
  CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f)
Proof
  strip_tac >>
  ‘L.Mem (CL_SetTheory_pt L)
     (CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f))’ by
    simp [CL_SetTheory_AccIter_mem_code_node] >>
  metis_tac [CL_SetTheory_AccIter_code_leaf, CL_SetTheory_not_mem_empty]
QED

Theorem AccIter_mem_tagged_code[local]:
  CL_SetTheory L ==> L.Mem a A ==>
  (L.Mem (CL_SetTheory_kpair L a q)
     (CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f)) <=>
   L.Mem q (CL_SetTheory_AccIter_code L A (f a)))
Proof
  rpt strip_tac >> simp [CL_SetTheory_AccIter_mem_code_node] >>
  metis_tac [CL_SetTheory_pt_ne_kpair, CL_SetTheory_kpair_inj]
QED

Theorem AccIter_subcode_eq[local]:
  CL_SetTheory L ==>
  CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node f) =
    CL_SetTheory_AccIter_code L A (CL_SetTheory_BT_node g) ==>
  !a. L.Mem a A ==>
    CL_SetTheory_AccIter_code L A (f a) = CL_SetTheory_AccIter_code L A (g a)
Proof
  rpt strip_tac >> irule CL_SetTheory_Subset_antisymm >>
  simp [CL_SetTheory_Subset_def] >> metis_tac [AccIter_mem_tagged_code]
QED

Theorem AccIter_unionTup_congr[local]:
  CL_SetTheory L ==> (!a. L.Mem a A ==> FF a = GG a) ==>
  CL_SetTheory_AccIter_unionTup L Is A FF = CL_SetTheory_AccIter_unionTup L Is A GG
Proof
  rpt strip_tac >> rw [FUN_EQ_THM, CL_SetTheory_AccIter_unionTup_def] >>
  AP_THM_TAC >> AP_TERM_TAC >> rw [FUN_EQ_THM] >> AP_TERM_TAC >>
  irule CL_SetTheory_image_congr >> simp [] >> rw [] >> res_tac >> simp []
QED

(* Lean: ConLeche.SetTheory.AccIter.stage_eq_of_code  SetModel_Access.lean:154 *)
Theorem CL_SetTheory_AccIter_stage_eq_of_code:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V) (T:'V CL_SetTheory_BT) (T':'V CL_SetTheory_BT).
       CL_SetTheory_AccIter_code L A T = CL_SetTheory_AccIter_code L A T' ==>
       CL_SetTheory_AccIter_stage L Is Phi A T = CL_SetTheory_AccIter_stage L Is Phi A T')
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  ho_match_mp_tac inftree_ind >>
  simp [oneTheory.FORALL_ONE] >> conj_tac
  >- (gen_tac >> Cases_on ‘T'’ >>
      gvs [] >> metis_tac [AccIter_code_leaf_ne_node]) >>
  rpt gen_tac >> strip_tac >> gen_tac >> Cases_on ‘T'’ >>
  gvs []
  >- metis_tac [AccIter_code_leaf_ne_node] >>
  strip_tac >> simp [CL_SetTheory_AccIter_stage_node] >>
  AP_TERM_TAC >> irule AccIter_unionTup_congr >>
  simp [] >> metis_tac [AccIter_subcode_eq]
QED
