Theory Frag_Access_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Univ_1 Frag_Univ_2 Frag_IndLib_1 Frag_LfpSet_1
Libs inftreeTheory

(* Lean: Fragment.InFam  Access.lean:64 *)
Definition InFam_def:
  InFam (L : 'V lib) (WW : 'i -> 'V) t <=> L.Mem (SND t) (WW (FST t))
End

(* Lean: Fragment.AccFam  Access.lean:68 *)
Definition AccFam_def:
  AccFam (L : 'V lib) n (phi : ('i -> 'V) -> 'k -> 'V) A <=>
    !WW. InUniv L n WW ==> !j x. L.Mem x (phi WW j) ==>
      ?B g. SetLib_Sub L B A /\
        (!a. L.Mem a B ==> InFam L WW (g a)) /\
        (!WW'. InUniv L n WW' ==>
          (!a. L.Mem a B ==> InFam L WW' (g a)) ==> L.Mem x (phi WW' j))
End

(* Lean: Fragment.AccFam.mono  Access.lean:80 *)
Theorem AccFam_mono:
  IndLib L ==> AccFam L n phi A ==> MonoFam L n phi
Proof
  rw[AccFam_def, MonoFam_def, FamLe_def, SetLib_Sub_def, InFam_def] >>
  qpat_x_assum `!WW. _` (qspec_then `WW` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`i`,`x`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `!WW'. _` (qspec_then `WW'` mp_tac) >>
  rpt (impl_tac >- metis_tac[]) >> simp[]
QED

(* Lean: Fragment.pcons  Access.lean:89 *)
Definition pcons_def:
  pcons (L : 'V lib) a q = L.tag 0 (L.tuple [a;q])
End

(* Lean: Fragment.pcons_inj  Access.lean:93 *)
Theorem pcons_inj:
  IndLib L ==> pcons L a q = pcons L a' q' ==> a = a' /\ q = q'
Proof
  rw[pcons_def, IndLib_def] >>
  `[a;q] = [a';q']` by metis_tac[] >> fs[]
QED

(* Lean: Fragment.pcons_ne_pt  Access.lean:98 *)
Theorem pcons_ne_pt:
  IndLib L ==> pcons L a q <> L.pt
Proof
  simp[pcons_def, IndLib_def]
QED

(* Lean: Fragment.pcons_mem_univ  Access.lean:100 *)
Theorem pcons_mem_univ:
  IndLib L ==> n <> 0 ==> L.Mem a (L.univv n) ==> L.Mem q (L.univv n) ==>
    L.Mem (pcons L a q) (L.univv n)
Proof
  rw[pcons_def, IndLib_def] >>
  first_x_assum irule >> simp[] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.pfst  Access.lean:109 *)
Definition pfst_def:
  pfst (L : 'V lib) b =
    if (?a q. pcons L a q = b) then (@a. ?q. pcons L a q = b) else L.pt
End

(* Lean: Fragment.psnd  Access.lean:114 *)
Definition psnd_def:
  psnd (L : 'V lib) b =
    if (?a q. pcons L a q = b) then
      (@q. pcons L (@a. ?q'. pcons L a q' = b) q = b)
    else L.pt
End

(* Lean: Fragment.pfst_pcons  Access.lean:118 *)
Theorem pfst_pcons:
  IndLib L ==> !a q. pfst L (pcons L a q) = a
Proof
  strip_tac >> rpt gen_tac >>
  `!b. (?r. pcons L b r = pcons L a q) <=> b = a` by
    (gen_tac >> eq_tac >> metis_tac[pcons_inj]) >>
  simp[pfst_def, SELECT_REFL]
QED

(* Lean: Fragment.psnd_pcons  Access.lean:124 *)
Theorem psnd_pcons:
  IndLib L ==> !a q. psnd L (pcons L a q) = q
Proof
  strip_tac >> rpt gen_tac >>
  `!b. (?r. pcons L b r = pcons L a q) <=> b = a` by
    (gen_tac >> eq_tac >> metis_tac[pcons_inj]) >>
  `!r. (pcons L a r = pcons L a q) <=> r = q` by
    (gen_tac >> eq_tac >> metis_tac[pcons_inj]) >>
  simp[psnd_def, SELECT_REFL]
QED

(* Lean: Fragment.accPathsN  Access.lean:130 *)
Definition accPathsN_def:
  (accPathsN (L : 'V lib) A 0 = L.one) /\
  (accPathsN L A (SUC k) =
    UnivLib_famUnion L A (\a. L.image (pcons L a) (accPathsN L A k)))
End

(* Lean: Fragment.accPaths  Access.lean:136 *)
Definition accPaths_def:
  accPaths (L : 'V lib) A = UnivLib_natUnion L (accPathsN L A)
End

Triviality Access_univ:
  IndLib L ==> UnivLib L
Proof
  simp[IndLib_def]
QED

Triviality Access_set:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

Triviality Access_mem_one:
  IndLib L ==> (L.Mem z L.one <=> z = L.pt)
Proof
  simp[IndLib_def, UnivLib_def, SetLib_def]
QED

Triviality Access_mem_image:
  IndLib L ==> (L.Mem z (L.image f A) <=> ?w. L.Mem w A /\ z = f w)
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.pt_mem_accPaths  Access.lean:140 *)
Theorem pt_mem_accPaths:
  IndLib L ==> !A. L.Mem L.pt (accPaths L A)
Proof
  rw[accPaths_def, UnivLib_mem_natUnion, Access_univ] >>
  qexists_tac `0` >> simp[accPathsN_def, Access_mem_one]
QED

(* Lean: Fragment.pcons_mem_accPaths  Access.lean:143 *)
Theorem pcons_mem_accPaths:
  IndLib L ==> L.Mem a A ==> L.Mem p (accPaths L A) ==>
    L.Mem (pcons L a p) (accPaths L A)
Proof
  rw[accPaths_def, UnivLib_mem_natUnion, Access_univ] >>
  qexists_tac `SUC k` >>
  simp[accPathsN_def, UnivLib_mem_famUnion, Access_univ, Access_mem_image] >>
  metis_tac[]
QED

Triviality Access_univ_trans:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> L.Mem x A ==>
    L.Mem x (L.univv n)
Proof
  REWRITE_TAC [UnivLib_def] >> strip_tac >> first_assum MATCH_ACCEPT_TAC
QED

Triviality Access_image_mem_univ:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    (!a. L.Mem a A ==> L.Mem (f a) (L.univv n)) ==>
    L.Mem (L.image f A) (L.univv n)
Proof
  REWRITE_TAC [UnivLib_def] >> strip_tac >> first_assum MATCH_ACCEPT_TAC
QED

(* Lean: Fragment.accPathsN_mem_univ  Access.lean:148 *)
Theorem accPathsN_mem_univ:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    !k. L.Mem (accPathsN L A k) (L.univv n)
Proof
  strip_tac >> strip_tac >> strip_tac >>
  `UnivLib L` by simp[Access_univ] >>
  Induct >> simp[accPathsN_def, UnivLib_one_mem_univ] >>
  irule UnivLib_famUnion_mem_univ >> simp[] >>
  rpt strip_tac >> irule Access_image_mem_univ >> simp[] >>
  rpt strip_tac >> irule pcons_mem_univ >>
  metis_tac[Access_univ_trans]
QED

(* Lean: Fragment.accPaths_mem_univ  Access.lean:156 *)
Theorem accPaths_mem_univ:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
    L.Mem (accPaths L A) (L.univv n)
Proof
  simp[accPaths_def, UnivLib_natUnion_mem_univ, Access_univ, accPathsN_mem_univ]
QED

(* Lean: Fragment.BT  Access.lean:163 *)
Datatype:
  BT = BT_wrap ((unit,unit,'V) inftree$inftree)
End

(* Aux: Wrap the unique unlabelled leaf. *)
Definition BT_leaf_def:
  BT_leaf : 'V BT = BT_wrap (inftree$iLf ())
End

(* Aux: Unwrap the representation for the node constructor and recursor. *)
Definition BT_unwrap_def:
  BT_unwrap (BT_wrap t) = t
End

(* Aux: Wrap the unlabelled node with a subtree for every V. *)
Definition BT_node_def:
  BT_node (f : 'V -> 'V BT) = BT_wrap (inftree$iNd () (BT_unwrap o f))
End

(* Aux: Induction on the unlabelled tree constructors. *)
Theorem BT_tree_ind:
  !P. P BT_leaf /\ (!f. (!a. P (f a)) ==> P (BT_node f)) ==>
    !t : 'V BT. P t
Proof
  gen_tac >> strip_tac >>
  `!t : (unit,unit,'V) inftree$inftree. P (BT_wrap t)` suffices_by
    (disch_tac >> gen_tac >> Cases_on `t` >> metis_tac []) >>
  ho_match_mp_tac inftreeTheory.inftree_ind >> conj_tac
  >- (Cases >> fs [BT_leaf_def]) >>
  Cases >> qx_gen_tac `f` >> strip_tac >>
  qpat_x_assum `!ff. _ ==> P (BT_node ff)` (qspec_then `BT_wrap o f` mp_tac) >>
  simp [BT_node_def, BT_unwrap_def, combinTheory.o_DEF, ETA_AX]
QED

(* Aux: Recursion via the unlabelled infinitely branching tree representation. *)
Definition BT_rec_def:
  BT_rec (z : 'r) (g : ('V -> 'r) -> 'r) (t : 'V BT) =
    (@h : (unit,unit,'V) inftree$inftree -> 'r.
       h (inftree$iLf ()) = z /\ !f. h (inftree$iNd () f) = g (h o f)) (BT_unwrap t)
End

(* Aux: Computation equations for the unlabelled tree recursor. *)
Theorem BT_rec_eq:
  (BT_rec (z : 'r) (g : ('V -> 'r) -> 'r) BT_leaf = z) /\
  (!f : 'V -> 'V BT. BT_rec z g (BT_node f) = g (\a. BT_rec z g (f a)))
Proof
  Q.SUBGOAL_THEN `?h : (unit,unit,'V) inftree$inftree -> 'r.
    h (inftree$iLf ()) = z /\ !f. h (inftree$iNd () f) = g (h o f)`
    (strip_assume_tac o SELECT_RULE)
  >- (qspecl_then [`\(u:unit). z`, `\(u:unit) (d:'V -> (unit,unit,'V) inftree$inftree) r. g r`]
       strip_assume_tac inftreeTheory.inftree_Axiom >> metis_tac []) >>
  conj_tac
  >- (PURE_REWRITE_TAC [BT_rec_def, BT_leaf_def, BT_unwrap_def] >> first_assum ACCEPT_TAC) >>
  gen_tac >> PURE_REWRITE_TAC [BT_rec_def, BT_node_def, BT_unwrap_def] >>
  qpat_x_assum `!d. _` (qspec_then `BT_unwrap o f` (fn th => ONCE_REWRITE_TAC [th])) >>
  simp [combinTheory.o_DEF]
QED

(* Lean: Fragment.AccIter.unionFam  Access.lean:173 *)
Definition AccIter_unionFam_def:
  AccIter_unionFam (L : 'V lib) A (FF : 'V -> 'i -> 'V) i =
    UnivLib_famUnion L A (\a. FF a i)
End

(* Lean: Fragment.AccIter.stage  Access.lean:177 *)
Definition AccIter_stage_def:
  AccIter_stage (L : 'V lib) (phi : ('i -> 'V) -> 'i -> 'V) A TT =
    BT_rec (\i. UnivLib_empty L) (\FF. phi (AccIter_unionFam L A FF)) TT
End

(* Aux: Stage equations at the two tree constructors. *)
Theorem AccIter_stage_eq:
  (AccIter_stage L phi A BT_leaf = (\i. UnivLib_empty L)) /\
  (!f. AccIter_stage L phi A (BT_node f) =
       phi (AccIter_unionFam L A (\a. AccIter_stage L phi A (f a))))
Proof
  simp [AccIter_stage_def, BT_rec_eq, combinTheory.o_DEF]
QED

(* Lean: Fragment.AccIter.code  Access.lean:183 *)
Definition AccIter_code_def:
  AccIter_code (L : 'V lib) A TT =
    BT_rec (UnivLib_empty L)
      (\FF. UnivLib_binUnion L L.one
              (UnivLib_famUnion L A (\a. L.image (pcons L a) (FF a)))) TT
End

(* Aux: Code equations at the two tree constructors. *)
Theorem AccIter_code_eq:
  (AccIter_code L A BT_leaf = UnivLib_empty L) /\
  (!f. AccIter_code L A (BT_node f) = UnivLib_binUnion L L.one
       (UnivLib_famUnion L A (\a. L.image (pcons L a) (AccIter_code L A (f a)))))
Proof
  simp [AccIter_code_def, BT_rec_eq, combinTheory.o_DEF]
QED

(* Lean: Fragment.AccIter.pick  Access.lean:191 *)
Definition AccIter_pick_def:
  AccIter_pick (L : 'V lib) A c =
    if (?TT. AccIter_code L A TT = c) then (@TT. AccIter_code L A TT = c)
    else BT_leaf
End

(* Lean: Fragment.AccIter.limFam  Access.lean:195 *)
Definition AccIter_limFam_def:
  AccIter_limFam (L : 'V lib) (phi : ('i -> 'V) -> 'i -> 'V) A i =
    UnivLib_famUnion L (L.power (accPaths L A))
      (\c. AccIter_stage L phi A (AccIter_pick L A c) i)
End

(* Lean: Fragment.AccIter.mem_unionFam  Access.lean:202 *)
Theorem AccIter_mem_unionFam:
  IndLib L ==> (L.Mem y (AccIter_unionFam L A FF i) <=>
    ?a. L.Mem a A /\ L.Mem y (FF a i))
Proof
  simp[AccIter_unionFam_def, UnivLib_mem_famUnion, Access_univ]
QED

(* Lean: Fragment.AccIter.mem_code_node  Access.lean:206 *)
Theorem AccIter_mem_code_node:
  IndLib L ==> (L.Mem p (AccIter_code L A (BT_node f)) <=>
    p = L.pt \/ ?a. L.Mem a A /\ ?q. L.Mem q (AccIter_code L A (f a)) /\
      p = pcons L a q)
Proof
  simp[AccIter_code_eq, UnivLib_mem_binUnion, UnivLib_mem_famUnion,
       Access_univ, Access_mem_one, Access_mem_image]
QED

(* Lean: Fragment.AccIter.code_sub  Access.lean:212 *)
Theorem AccIter_code_sub:
  IndLib L ==> !TT. SetLib_Sub L (AccIter_code L A TT) (accPaths L A)
Proof
  strip_tac >> ho_match_mp_tac BT_tree_ind >> conj_tac
  >- simp[AccIter_code_eq, UnivLib_empty_sub, Access_univ] >>
  rw[SetLib_Sub_def, AccIter_mem_code_node] >>
  metis_tac[pt_mem_accPaths, pcons_mem_accPaths]
QED

Triviality Access_BT_cases:
  !TT. TT = BT_leaf \/ ?f. TT = BT_node f
Proof
  ho_match_mp_tac BT_tree_ind >> metis_tac[]
QED

Triviality Access_code_node_ne_leaf:
  IndLib L ==> AccIter_code L A (BT_node f) <> AccIter_code L A BT_leaf
Proof
  strip_tac >> disch_tac >>
  `L.Mem L.pt (AccIter_code L A (BT_node f))` by simp[AccIter_mem_code_node] >>
  qpat_x_assum `AccIter_code L A (BT_node f) = AccIter_code L A BT_leaf`
    (fn eq => qpat_x_assum `L.Mem L.pt (AccIter_code L A (BT_node f))`
      (mp_tac o SUBS [eq])) >>
  simp[AccIter_code_eq, UnivLib_not_mem_empty, Access_univ]
QED

Triviality Access_pcons_mem_code_node:
  IndLib L ==>
  (L.Mem (pcons L a q) (AccIter_code L A (BT_node f)) <=>
   L.Mem a A /\ L.Mem q (AccIter_code L A (f a)))
Proof
  rw[AccIter_mem_code_node, pcons_ne_pt] >> metis_tac[pcons_inj]
QED

Triviality Access_code_children:
  IndLib L ==> AccIter_code L A (BT_node f) = AccIter_code L A (BT_node g) ==>
  L.Mem a A ==> AccIter_code L A (f a) = AccIter_code L A (g a)
Proof
  rpt strip_tac >>
  `!q. L.Mem q (AccIter_code L A (f a)) <=> L.Mem q (AccIter_code L A (g a))` by
    (gen_tac >> metis_tac[Access_pcons_mem_code_node]) >>
  irule SetLib_Sub_antisymm >> qexists_tac `L` >>
  simp[Access_set, SetLib_Sub_def] >> metis_tac[]
QED

(* Lean: Fragment.AccIter.stage_eq_of_code  Access.lean:221 *)
Theorem AccIter_stage_eq_of_code:
  IndLib L ==> !TT TT'. AccIter_code L A TT = AccIter_code L A TT' ==>
    AccIter_stage L phi A TT = AccIter_stage L phi A TT'
Proof
  strip_tac >> ho_match_mp_tac BT_tree_ind >> conj_tac
  >- (gen_tac >> strip_assume_tac (Q.SPEC `TT'` Access_BT_cases) >>
      metis_tac[Access_code_node_ne_leaf]) >>
  qx_gen_tac `f` >> strip_tac >> qx_gen_tac `TT'` >>
  strip_assume_tac (Q.SPEC `TT'` Access_BT_cases)
  >- metis_tac[Access_code_node_ne_leaf] >>
  strip_tac >> simp[AccIter_stage_eq] >> AP_TERM_TAC >>
  rw[FUN_EQ_THM, AccIter_unionFam_def] >>
  irule UnivLib_famUnion_congr >> simp[Access_univ] >>
  rpt strip_tac >> metis_tac[Access_code_children]
QED
