Theory CL3_Verify_Inductives_PosAnn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PosTree.ann  Verify_Inductives_PosAnn.lean:27 *)
Definition CL_PosTree_ann_def:
  (CL_PosTree_ann : num -> num -> CL_PosTree -> (CL_PosTree # num) list) (par:num) (off:num)
    (CL_PosTree_node occ anc key grp kids) =
    (CL_PosTree_node occ anc key grp kids, par) :: CL_PosTree_annF (off + 1) (off + 1) kids /\
  (CL_PosTree_annF : num -> num -> CL_PosTree list -> (CL_PosTree # num) list) (par:num) (off:num) [] = [] /\
  (CL_PosTree_annF : num -> num -> CL_PosTree list -> (CL_PosTree # num) list) (par:num) (off:num)
    ((t:CL_PosTree) :: (ts:CL_PosTree list)) =
    CL_PosTree_ann par off t ++ CL_PosTree_annF par (off + LENGTH (CL_PosTree_nodes t)) ts
End

(* Lean: ConLeche.PosTree.annF  Verify_Inductives_PosAnn.lean:32 *)
(* defined with CL_PosTree_ann above *)

Theorem ann_fst_mutual[local]:
  (!t par off. MAP (\x. FST x) (CL_PosTree_ann par off t) = CL_PosTree_nodes t) /\
  (!ts par off. MAP (\x. FST x) (CL_PosTree_annF par off ts) = CL_PosTree_forest ts)
Proof
  ho_match_mp_tac CL_PosTree_induction >>
  simp [CL_PosTree_ann_def, CL_PosTree_nodes_def, MAP_APPEND]
QED

(* Lean: ConLeche.PosTree.ann_fst  Verify_Inductives_PosAnn.lean:40 *)
Theorem CL_PosTree_ann_fst:
  !(par:num) (off:num) (t:CL_PosTree).
    MAP (\(x:CL_PosTree # num). FST x) (CL_PosTree_ann par off t) = CL_PosTree_nodes t
Proof
  simp [ann_fst_mutual]
QED

(* Lean: ConLeche.PosTree.annF_fst  Verify_Inductives_PosAnn.lean:43 *)
Theorem CL_PosTree_annF_fst:
  !(par:num) (off:num) (ts:CL_PosTree list).
    MAP (\(x:CL_PosTree # num). FST x) (CL_PosTree_annF par off ts) = CL_PosTree_forest ts
Proof
  simp [ann_fst_mutual]
QED

(* Lean: ConLeche.PosTree.ann_length  Verify_Inductives_PosAnn.lean:50 *)
Theorem CL_PosTree_ann_length:
  !(par:num) (off:num) (t:CL_PosTree). LENGTH (CL_PosTree_ann par off t) = LENGTH (CL_PosTree_nodes t)
Proof
  rpt gen_tac >>
  mp_tac (AP_TERM ``LENGTH : CL_PosTree list -> num``
    (Q.SPECL [`par`, `off`, `t`] CL_PosTree_ann_fst)) >>
  simp [LENGTH_MAP]
QED

(* Lean: ConLeche.AnnParOk  Verify_Inductives_PosAnn.lean:54 *)
Definition CL_AnnParOk_def:
  (CL_AnnParOk : num -> num -> CL_PosTree list -> (CL_PosTree # num) list -> bool) (par:num) (off:num)
    (roots:CL_PosTree list)
    (SS:(CL_PosTree # num) list) <=>
    !(q:num) (u:CL_PosTree) (p:num).
      oEL q SS = SOME (u, p) ==>
      p = par /\ MEM u roots \/
      off < p /\
      p <= off + q /\
      (?(e:CL_PosTree # num). oEL (p - 1 - off) SS = SOME e /\ MEM u (CL_PosTree_kids (FST e)))
End

(* Lean: ConLeche.AnnKidsOk  Verify_Inductives_PosAnn.lean:61 *)
Definition CL_AnnKidsOk_def:
  (CL_AnnKidsOk : num -> (CL_PosTree # num) list -> bool) (off:num) (SS:(CL_PosTree # num) list) <=>
    !(q:num) (u:CL_PosTree) (p:num).
      oEL q SS = SOME (u, p) ==>
      (!(k:CL_PosTree). MEM k (CL_PosTree_kids u) ==> (?(q':num). oEL q' SS = SOME (k, off + q + 1)))
End

(* Lean: ConLeche.PosTree.height_pos  Verify_Inductives_PosAnn.lean:66 *)
Theorem CL_PosTree_height_pos:
  !(t:CL_PosTree). 0 < CL_PosTree_height t
Proof
  Cases_on `t` >> simp [CL_PosTree_height_def]
QED

Theorem oEL_append_offset[local]:
  !xs ys j. oEL (LENGTH xs + j) (xs ++ ys) = oEL j ys
Proof
  Induct >> simp [ADD_CLAUSES, oEL_def] >> metis_tac [ADD_COMM]
QED

(* Lean: ConLeche.PosTree.annF_root  Verify_Inductives_PosAnn.lean:70 *)
Theorem CL_PosTree_annF_root:
  !(par:num) (off:num) (ts:CL_PosTree list) (k:CL_PosTree).
    MEM k ts ==> (?(q:num). oEL q (CL_PosTree_annF par off ts) = SOME (k, par))
Proof
  rpt gen_tac >> map_every qid_spec_tac [`k`, `off`, `ts`] >>
  Induct_on `ts` >> simp [CL_PosTree_ann_def] >>
  rpt gen_tac >> strip_tac
  >- (gvs [] >> qexists_tac `0` >> Cases_on `h` >>
      simp [CL_PosTree_ann_def, oEL_def]) >>
  first_x_assum (qspecl_then [`off + LENGTH (CL_PosTree_nodes h)`, `k`] mp_tac) >>
  simp [] >> strip_tac >>
  qexists_tac `LENGTH (CL_PosTree_ann par off h) + q` >>
  simp [oEL_append_offset]
QED
