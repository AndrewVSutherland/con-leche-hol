Theory CL3_Semantics_Tower_BlockTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower
  CLT_SetModel_Value CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops
  CL3_Semantics_BasisType_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.ndMkTowerAV  Semantics_Tower_BlockTower.lean:50 *)
Definition CL_Semantics_ndMkTowerAV_def:
  (CL_Semantics_ndMkTowerAV : num -> (num -> CL_Term_Term) -> (num -> CL_Term_Term) -> num -> num -> CL_Term_Term)
    (r:num)
    (Gty:num -> CL_Term_Term)
    (G:num -> CL_Term_Term)
    _
    0 =
    CL_Term_Term_const CL_Term_BConst_punitUnit [r] /\
  (CL_Semantics_ndMkTowerAV : num -> (num -> CL_Term_Term) -> (num -> CL_Term_Term) -> num -> num -> CL_Term_Term)
    (r:num)
    (Gty:num -> CL_Term_Term)
    (G:num -> CL_Term_Term)
    (s:num)
    (SUC (n:num)) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_psigmaMk [r; r])
      [Gty s;
       CL_Term_Term_lam (Gty s) (CL_Semantics_ndTowerAV r Gty (s + 1) 1 n);
       G s;
       CL_Semantics_ndMkTowerAV r Gty G (s + 1) n]
End

(* Lean: ConLeche.Semantics.ndMkTowerSet  Semantics_Tower_BlockTower.lean:60 *)
Definition CL_Semantics_ndMkTowerSet_def:
  (CL_Semantics_ndMkTowerSet : 'V CL_SetTheory_ops -> (num -> 'V) -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (g:num -> 'V)
    _
    0 =
    CL_SetTheory_empty L /\
  (CL_Semantics_ndMkTowerSet : 'V CL_SetTheory_ops -> (num -> 'V) -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (g:num -> 'V)
    (s:num)
    (SUC (n:num)) =
    CL_SetTheory_spair L (g s) (CL_Semantics_ndMkTowerSet L g (s + 1) n)
End

(* Lean: ConLeche.Semantics.ndMkTowerSet_eq_mkTower  Semantics_Tower_BlockTower.lean:65 *)
Theorem CL_Semantics_ndMkTowerSet_eq_mkTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(g:num -> 'V) (n:num) (s:num).
       CL_Semantics_ndMkTowerSet L g s n =
         CL_SetTheory_Tower_mkTower L (MAP (\(i:num). g (s + i)) (COUNT_LIST n)))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `n` >>
  simp [CL_Semantics_ndMkTowerSet_def, COUNT_LIST_def,
        CL_SetTheory_Tower_mkTower_def, MAP_MAP_o, o_DEF, GSYM ADD1,
        ADD_CLAUSES] >>
  gen_tac >> ntac 2 AP_TERM_TAC >> simp [MAP_EQ_f] >> metis_tac [ADD_COMM]
QED

(* Lean: ConLeche.Semantics.ndMkTowerSet_mem  Semantics_Tower_BlockTower.lean:78 *)
Theorem CL_Semantics_ndMkTowerSet_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(FF:num -> 'V) (g:num -> 'V) (n:num) (s:num).
          (!(m:num). m < s + n ==> L.Mem (g m) (FF m)) ==>
          L.Mem (CL_Semantics_ndMkTowerSet L g s n) (CL_SetModel_ndTowerSet L r FF s n)))
Proof
  ntac 2 (gen_tac >> disch_tac) >> ntac 2 gen_tac >>
  Induct_on `n` >|
  [simp [CL_Semantics_ndMkTowerSet_def, CL_SetModel_ndTowerSet_def] >>
   metis_tac [CL_SetTheory_unitAt_pos, CL_SetTheory_unitAt_mem_unitSetAt],
   rpt strip_tac >>
   `L.Mem (g s) (FF s)` by
     (first_x_assum (qspec_then `s` irule) >> decide_tac) >>
   `L.Mem (CL_Semantics_ndMkTowerSet L g (s + 1) n)
          (CL_SetModel_ndTowerSet L r FF (s + 1) n)` by
     (first_x_assum (qspec_then `s + 1` irule) >>
      `s + 1 + n = s + SUC n` by decide_tac >> simp []) >>
   simp [CL_Semantics_ndMkTowerSet_def, CL_SetModel_ndTowerSet_def] >>
   irule CL_SetTheory_spair_mem >> simp []]
QED

(* Lean: ConLeche.Semantics.ndMkTowerSet_zero  Semantics_Tower_BlockTower.lean:92 *)
Theorem CL_Semantics_ndMkTowerSet_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(g:num -> 'V) (n:num).
       CL_Semantics_ndMkTowerSet L g 0 n = CL_SetTheory_Tower_mkTower L (MAP g (COUNT_LIST n)))
Proof
  simp [CL_Semantics_ndMkTowerSet_eq_mkTower, ETA_AX]
QED

(* Lean: ConLeche.Semantics.projS_ndMkTowerSet  Semantics_Tower_BlockTower.lean:98 *)
Theorem CL_Semantics_projS_ndMkTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(g:num -> 'V) (n:num) (s:num) (i:num).
       i < n ==> CL_SetTheory_Tower_projS L i (CL_Semantics_ndMkTowerSet L g s n) = g (s + i))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `n` >|
  [simp [],
   gen_tac >> Cases_on `i` >>
   simp [CL_Semantics_ndMkTowerSet_def, CL_SetTheory_Tower_projS_def,
         CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair,
         GSYM ADD1, ADD_CLAUSES] >>
   metis_tac [ADD_COMM]]
QED

(* Lean: ConLeche.Semantics.psigmaMkV_rr_mem  Semantics_Tower_BlockTower.lean:111 *)
Theorem CL_Semantics_psigmaMkV_rr_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       L.Mem (CL_SetModel_psigmaMkV L r r)
         (CL_SetModel_piV L (CL_SetTheory_univ L r)
            (\(A:'V).
               CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L r A)
                 (\(B:'V).
                    CL_SetModel_piV L A
                      (\(a:'V).
                         CL_SetModel_piV L (CL_SetTheory_app L B a)
                           (\(x:'V). CL_SetTheory_sigmaSet L r A (\(x1:'V). CL_SetTheory_app L B x1)))))))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`r`, `r`] mp_tac) CL_SetModel_psigmaMkV_mem >>
  simp [MAX_IDEM]
QED
