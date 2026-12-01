Theory CL3_SetModel_Access_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Tg CL3_SetModel_Iter_1 CL3_SetTheory_Derive_Tg_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.InTup  SetModel_Access.lean:52 *)
Definition CL_SetTheory_InTup_def:
  (CL_SetTheory_InTup : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> (num -> 'V) -> num # ('V # 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (Is:num -> 'V)
    (X:num -> 'V)
    (t:num # ('V # 'V)) <=>
    FST t < k /\
    L.Mem (FST (SND t)) (Is (FST t)) /\
    L.Mem (SND (SND t)) (CL_SetTheory_app L (X (FST t)) (FST (SND t)))
End

(* Lean: ConLeche.SetTheory.AccTuple  SetModel_Access.lean:56 *)
Definition CL_SetTheory_AccTuple_def:
  (CL_SetTheory_AccTuple : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> num -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (kI:num)
    (IsI:num -> 'V)
    (kO:num)
    (IsO:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V)
    (A:'V) <=>
    !(X:num -> 'V).
      CL_SetTheory_InTupleSpace L w kI IsI X ==>
      (!(m:num).
         m < kO ==>
         (!(i:'V).
            L.Mem i (IsO m) ==>
            (!(x:'V).
               L.Mem x (CL_SetTheory_app L (Phi X m) i) ==>
               (?(B:'V) (g:'V -> num # ('V # 'V)).
                  CL_SetTheory_Subset L B A /\
                  (!(a:'V). L.Mem a B ==> CL_SetTheory_InTup L kI IsI X (g a)) /\
                  (!(X':num -> 'V).
                     CL_SetTheory_InTupleSpace L w kI IsI X' ==>
                     (!(a:'V). L.Mem a B ==> CL_SetTheory_InTup L kI IsI X' (g a)) ==>
                     L.Mem x (CL_SetTheory_app L (Phi X' m) i))))))
End

(* Lean: ConLeche.SetTheory.accPathsN  SetModel_Access.lean:67 *)
Definition CL_SetTheory_accPathsN_def:
  (CL_SetTheory_accPathsN : 'V CL_SetTheory_ops -> 'V -> num -> 'V) (L:'V CL_SetTheory_ops) (A:'V) 0 =
    CL_SetTheory_unitSet L /\
  (CL_SetTheory_accPathsN : 'V CL_SetTheory_ops -> 'V -> num -> 'V) (L:'V CL_SetTheory_ops) (A:'V)
    (SUC (n:num)) =
    CL_SetTheory_sigmaPairs L A (\(x:'V). CL_SetTheory_accPathsN L A n)
End

(* Lean: ConLeche.SetTheory.accPaths  SetModel_Access.lean:72 *)
Definition CL_SetTheory_accPaths_def:
  (CL_SetTheory_accPaths : 'V CL_SetTheory_ops -> 'V -> 'V) (L:'V CL_SetTheory_ops) (A:'V) =
    CL_SetTheory_Tower_natUnion L (CL_SetTheory_accPathsN L A)
End

(* Lean: ConLeche.SetTheory.pt_mem_accPaths  SetModel_Access.lean:75 *)
Theorem CL_SetTheory_pt_mem_accPaths:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V). L.Mem (CL_SetTheory_pt L) (CL_SetTheory_accPaths L A))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_accPaths_def, CL_SetTheory_Tower_mem_natUnion] >>
  qexists_tac `0` >>
  simp [CL_SetTheory_accPathsN_def, CL_SetTheory_pt_mem_unitSet]
QED

(* Lean: ConLeche.SetTheory.kpair_mem_accPaths  SetModel_Access.lean:78 *)
Theorem CL_SetTheory_kpair_mem_accPaths:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (a:'V) (p:'V).
       L.Mem a A ==>
       L.Mem p (CL_SetTheory_accPaths L A) ==>
       L.Mem (CL_SetTheory_kpair L a p) (CL_SetTheory_accPaths L A))
Proof
  rw [CL_SetTheory_accPaths_def, CL_SetTheory_Tower_mem_natUnion] >>
  qexists_tac `SUC n` >>
  simp [CL_SetTheory_accPathsN_def, CL_SetTheory_mem_sigmaPairs] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.accPaths_mem  SetModel_Access.lean:83 *)
Theorem CL_SetTheory_accPaths_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(A:'V). L.Mem A (CL_SetTheory_tg L w) ==> L.Mem (CL_SetTheory_accPaths L A) (CL_SetTheory_tg L w)))
Proof
  rpt strip_tac >>
  rw [CL_SetTheory_accPaths_def] >>
  irule CL_SetTheory_Tower_natUnion_mem_tg_pos >> simp [] >>
  Induct >> simp [CL_SetTheory_accPathsN_def, CL_SetTheory_unitSet_mem_tg] >>
  irule CL_IsTGUniverse_sigmaPairs_mem >>
  simp [CL_SetTheory_tg_isTGUniverse]
QED
