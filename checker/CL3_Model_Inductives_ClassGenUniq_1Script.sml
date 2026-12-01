Theory CL3_Model_Inductives_ClassGenUniq_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Univ CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_TupleTower CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecGraph_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1 CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genUniq_clause_inj[local]:
  CL_SetTheory L /\ CL_Model_LfpClause L acval D /\ D.w psi <> 0 /\ c < D.N /\
  CL_Model_LfpDatum_HFits L D psi fr (CL_Model_LfpDatum_carrier L D psi fr) i c j fs /\
  CL_Model_LfpDatum_HFits L D psi fr (CL_Model_LfpDatum_carrier L D psi fr) i c j' fs' /\
  D.inj psi c j fs = D.inj psi c j' fs' ==>
  j = j' /\ fs = fs'
Proof
  strip_tac >>
  qpat_x_assum `CL_Model_LfpClause _ _ _` (mp_tac o REWRITE_RULE [CL_Model_LfpClause_def]) >>
  disch_then (fn th => assume_tac (List.nth (CONJUNCTS th, 7))) >>
  fs [CL_Model_LfpDatum_HFits_def] >>
  metis_tac [CL_Semantics_SpineFit_length_eq]
QED

(* Lean: ConLeche.Model.genUniq  Model_Inductives_ClassGenUniq.lean:50 *)
Theorem CL_Model_genUniq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (KK:num) (nCt:num -> num) (Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (injX:num -> num -> 'V list -> 'V) (fit:'V list -> num -> 'V -> num -> 'V list -> bool) (xs:'V list) (D:num -> 'V CL_Model_LfpDatum) (psi:num -> CL_Name -> num) (fr:num -> num -> 'V) (m:num -> num).
       (!(c:num). c < KK ==> (!(t:'V). L.Mem t (Is xs c) ==> CL_Model_LfpClause L acval (D c))) ==>
       (!(c:num). c < KK ==> (!(t:'V). L.Mem t (Is xs c) ==> m c < (D c).N)) ==>
       (!(c:num).
          c < KK ==>
          (!(t:'V).
             L.Mem t (Is xs c) ==> (!(j:num) (fs:'V list). injX c j fs = (D c).inj (psi c) (m c) j fs))) ==>
       (!(c:num).
          c < KK ==>
          (!(t:'V) (j:num) (fs:'V list).
             L.Mem t (Is xs c) ==>
             fit xs c t j fs ==>
             CL_Model_LfpDatum_HFits L (D c) (psi c) (fr c)
               (CL_Model_LfpDatum_carrier L (D c) (psi c) (fr c))
               t
               (m c)
               j
               fs)) ==>
       (!(ell:num) (concl:num -> CL_Term_Term) (uX:num -> num) (nIdxX:num -> num) (rho:num -> 'V).
          (!(c:num).
             c < KK ==>
             (!(i:'V).
                L.Mem i (Is xs c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (Cr xs c) i) ==>
                   L.Mem
                     (CL_Semantics_interp L
                        (CL_Semantics_consList (xs ++ (CL_Semantics_isOfW L (uX c) (nIdxX c) i ++ [x])) rho)
                        (concl c))
                     (CL_SetTheory_univ L ell)))) ==>
          (ell <> 0 ==>
           (!(c:num).
              c < KK ==>
              (D c).w (psi c) = 0 ==>
              (!(t:'V).
                 L.Mem t (Is xs c) ==>
                 (!(j:num) (fs:'V list) (j':num) (fs':'V list).
                    fit xs c t j fs ==> fit xs c t j' fs' ==> j = j' /\ fs = fs')))) ==>
          (!(u:'V).
             L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
             (!(e:num # (num # 'V list)) (e':num # (num # 'V list)).
                CL_Model_graphDecG L Is injX nCt KK fit xs u e ==>
                CL_Model_graphDecG L Is injX nCt KK fit xs u e' ==>
                e = e' \/
                (!(v:'V) (v':'V).
                   L.Mem v (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                   L.Mem v' (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                   v = v')))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `ell = 0`
  >- (qpat_x_assum `ell = 0` SUBST_ALL_TAC >>
      qpat_x_assum `CL_SetTheory L` (fn h =>
        assume_tac h >>
        Q.ISPECL_THEN [`CL_SetTheory_unionSet L KK (Is xs) (Cr xs)`,
          `CL_Model_graphDecG L Is injX nCt KK fit xs`,
          `CL_Model_blockRecMot L KK concl uX nIdxX rho xs`] mp_tac
          (MATCH_MP CL_SetTheory_huniq_of_prop h)) >>
      impl_tac
      >- (qpat_x_assum `CL_SetTheory L` (fn h =>
            Q.ISPECL_THEN [`KK`,`0:num`,`concl`,`uX`,`nIdxX`,`rho`,`xs`,`Is xs`,`Cr xs`] mp_tac
              (MATCH_MP CL_Model_blockRecMot_mem_univ h)) >>
          simp []) >>
      metis_tac []) >>
  disj1_tac >>
  PairCases_on `e` >> PairCases_on `e'` >>
  fs [CL_Model_graphDecG_def] >>
  `e0 = e'0 /\ i = i' /\ injX e0 e1 e2 = injX e'0 e'1 e'2` by
    metis_tac [CL_SetTheory_tagged_inj] >>
  fs [] >>
  Cases_on `(D e'0).w (psi e'0) = 0` >- metis_tac [] >>
  metis_tac [genUniq_clause_inj]
QED
