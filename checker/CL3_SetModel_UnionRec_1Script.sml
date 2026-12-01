Theory CL3_SetModel_UnionRec_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Omega CL_SetTheory_Derive_Pair_1
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sep CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Graphs_1
  CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2 CL3_SetModel_TaggedSum_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.tagged  SetModel_UnionRec.lean:29 *)
Definition CL_SetTheory_tagged_def:
  (CL_SetTheory_tagged : 'V CL_SetTheory_ops -> num -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops) (c:num)
    (i:'V)
    (x:'V) =
    CL_SetTheory_kpair L (CL_SetTheory_vnat L c) (CL_SetTheory_kpair L i x)
End

(* Lean: ConLeche.SetTheory.tagged_inj  SetModel_UnionRec.lean:32 *)
Theorem CL_SetTheory_tagged_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:num) (c':num) (i:'V) (x:'V) (i':'V) (x':'V).
       CL_SetTheory_tagged L c i x = CL_SetTheory_tagged L c' i' x' ==> c = c' /\ i = i' /\ x = x')
Proof
  rw [CL_SetTheory_tagged_def] >>
  metis_tac [CL_SetTheory_kpair_inj, CL_SetTheory_vnat_inj]
QED

(* Lean: ConLeche.SetTheory.unionSet  SetModel_UnionRec.lean:39 *)
Definition CL_SetTheory_unionSet_def:
  (CL_SetTheory_unionSet : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> (num -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (Is:num -> 'V)
    (X:num -> 'V) =
    CL_SetTheory_sigmaPairs L
      (CL_SetTheory_sep L (CL_SetTheory_omega L) (\(c:'V). ?(n:num). n < k /\ c = CL_SetTheory_vnat L n))
      (CL_SetTheory_Tower_natFibre L
         (\(c:num). CL_SetTheory_sigmaPairs L (Is c) (\(i:'V). CL_SetTheory_app L (X c) i)))
End

(* Lean: ConLeche.SetTheory.mem_unionSet  SetModel_UnionRec.lean:45 *)
Theorem CL_SetTheory_mem_unionSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (Is:num -> 'V) (X:num -> 'V) (u:'V).
       L.Mem u (CL_SetTheory_unionSet L k Is X) <=>
         (?(c:num).
            c < k /\
            (?(i:'V).
               L.Mem i (Is c) /\
               (?(x:'V). L.Mem x (CL_SetTheory_app L (X c) i) /\ u = CL_SetTheory_tagged L c i x))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_SetTheory_unionSet_def, CL_SetTheory_mem_sigmaPairs,
        CL_SetTheory_mem_sep, CL_SetTheory_tagged_def] >>
  eq_tac >> strip_tac
  >- (gvs [CL_SetTheory_Tower_natFibre_vnat, CL_SetTheory_mem_sigmaPairs] >>
      metis_tac [])
  >- (qexists_tac `CL_SetTheory_vnat L c` >>
      simp [CL_SetTheory_vnat_mem_omega, CL_SetTheory_Tower_natFibre_vnat,
            CL_SetTheory_mem_sigmaPairs] >>
      metis_tac [])
QED

(* Lean: ConLeche.SetTheory.tagged_mem_unionSet  SetModel_UnionRec.lean:61 *)
Theorem CL_SetTheory_tagged_mem_unionSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (Is:num -> 'V) (X:num -> 'V) (c:num).
       c < k ==>
       (!(i:'V) (x:'V).
          L.Mem i (Is c) ==>
          L.Mem x (CL_SetTheory_app L (X c) i) ==>
          L.Mem (CL_SetTheory_tagged L c i x) (CL_SetTheory_unionSet L k Is X)))
Proof
  rw [CL_SetTheory_mem_unionSet] >> metis_tac []
QED
