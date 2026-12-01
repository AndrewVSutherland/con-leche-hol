Theory CL3_Model_Inductives_BlockRecPreRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Env CLT3_Kernel_Env CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Term_Subst CLT_Kernel_Name
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CL_SetTheory_Derive_Univ_1 CL3_SetModel_UnionRec_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecNCt  Model_Inductives_BlockRecPreRun.lean:173 *)
Definition CL_Model_blockRecNCt_def:
  (CL_Model_blockRecNCt : (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> num -> num)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (c:num) =
    LENGTH (SND (SND (SND (CL_List_getD rs c (CL_instInhabitedConstantVal, ([], (0, [])))))))
End

(* Lean: ConLeche.Model.tagDec  Model_Inductives_BlockRecPreRun.lean:195 *)
Definition CL_Model_tagDec_def:
  (CL_Model_tagDec : 'V CL_SetTheory_ops -> num -> 'V -> num # ('V # 'V)) (L:'V CL_SetTheory_ops) (KK:num)
    (u:'V) =
    if ?(p:num # ('V # 'V)). FST p < KK /\ u = CL_SetTheory_tagged L (FST p) (FST (SND p)) (SND (SND p)) then
      @(p:num # ('V # 'V)). FST p < KK /\ u = CL_SetTheory_tagged L (FST p) (FST (SND p)) (SND (SND p))
    else
      (0, (CL_SetTheory_pt L, CL_SetTheory_pt L))
End

(* Lean: ConLeche.Model.tagDec_tagged  Model_Inductives_BlockRecPreRun.lean:199 *)
Theorem CL_Model_tagDec_tagged:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num).
       c < KK ==> (!(i:'V) (x:'V). CL_Model_tagDec L KK (CL_SetTheory_tagged L c i x) = (c, (i, x))))
Proof
  rpt strip_tac >>
  ‘?(p:num # ('V # 'V)). FST p < KK /\ CL_SetTheory_tagged L c i x = CL_SetTheory_tagged L (FST p) (FST (SND p)) (SND (SND p))’
    by (qexists_tac ‘(c,(i,x))’ >> simp[]) >>
  rewrite_tac[CL_Model_tagDec_def] >>
  IF_CASES_TAC >- (
    SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
    rpt strip_tac >> drule CL_SetTheory_tagged_inj >> disch_then drule >>
    PairCases_on ‘x'’ >> gvs[]) >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.blockRecMot  Model_Inductives_BlockRecPreRun.lean:209 *)
Definition CL_Model_blockRecMot_def:
  (CL_Model_blockRecMot : 'V CL_SetTheory_ops -> num -> (num -> CL_Term_Term) -> (num -> num) -> (num -> num) -> (num -> 'V) -> 'V list -> 'V -> 'V)
    (L:'V CL_SetTheory_ops)
    (KK:num)
    (concl:num -> CL_Term_Term)
    (uOf:num -> num)
    (nIdxOf:num -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (u:'V) =
    CL_Semantics_interp L
      (CL_Semantics_consList
         (xs ++
            (CL_Semantics_isOfW L (uOf (FST (CL_Model_tagDec L KK u)))
               (nIdxOf (FST (CL_Model_tagDec L KK u)))
               (FST (SND (CL_Model_tagDec L KK u))) ++
               [SND (SND (CL_Model_tagDec L KK u))]))
         rho)
      (concl (FST (CL_Model_tagDec L KK u)))
End

(* Lean: ConLeche.Model.blockRecMot_tagged  Model_Inductives_BlockRecPreRun.lean:218 *)
Theorem CL_Model_blockRecMot_tagged:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num).
       c < KK ==>
       (!(concl:num -> CL_Term_Term) (uOf:num -> num) (nIdxOf:num -> num) (rho:num -> 'V) (xs:'V list) (i:'V) (x:'V).
          CL_Model_blockRecMot L KK concl uOf nIdxOf rho xs (CL_SetTheory_tagged L c i x) =
            CL_Semantics_interp L
              (CL_Semantics_consList (xs ++ (CL_Semantics_isOfW L (uOf c) (nIdxOf c) i ++ [x])) rho)
              (concl c)))
Proof
  rpt strip_tac >> simp[CL_Model_blockRecMot_def] >>
  drule_all CL_Model_tagDec_tagged >> simp[]
QED

(* Lean: ConLeche.Model.blockRecMot_mem_univ  Model_Inductives_BlockRecPreRun.lean:224 *)
Theorem CL_Model_blockRecMot_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (ell:num) (concl:num -> CL_Term_Term) (uOf:num -> num) (nIdxOf:num -> num) (rho:num -> 'V) (xs:'V list) (Is:num -> 'V) (Cr:num -> 'V).
       (!(c:num).
          c < KK ==>
          (!(i:'V).
             L.Mem i (Is c) ==>
             (!(x:'V).
                L.Mem x (CL_SetTheory_app L (Cr c) i) ==>
                L.Mem
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ (CL_Semantics_isOfW L (uOf c) (nIdxOf c) i ++ [x])) rho)
                     (concl c))
                  (CL_SetTheory_univ L ell)))) ==>
       (!(u:'V).
          L.Mem u (CL_SetTheory_unionSet L KK Is Cr) ==>
          L.Mem (CL_Model_blockRecMot L KK concl uOf nIdxOf rho xs u) (CL_SetTheory_univ L ell)))
Proof
  rpt strip_tac >>
  drule CL_SetTheory_mem_unionSet >> disch_then (qspecl_then [‘KK’,‘Is’,‘Cr’,‘u’] mp_tac) >>
  rw[] >> gvs[] >>
  drule_all CL_Model_blockRecMot_tagged >>
  rename1 ‘CL_SetTheory_tagged L c i x’ >>
  qspecl_then [‘L’] mp_tac CL_Model_blockRecMot_tagged >> simp[] >>
  disch_then (qspecl_then [‘KK’,‘c’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘concl’,‘uOf’,‘nIdxOf’,‘rho’,‘xs’,‘i’,‘x’] mp_tac) >> 
  rw[] >> first_x_assum drule_all >> simp[]
QED

(* Lean: ConLeche.Model.interp_Rb_chain  Model_Inductives_BlockRecPreRun.lean:253 *)
Theorem CL_Model_interp_Rb_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (a:num -> 'V) (rho:num -> 'V) (ws:'V list) (ihvals:'V list) (Rb0:CL_Term_Term).
       CL_Semantics_interp L
         (CL_Semantics_consList ihvals (CL_Semantics_consList ws (CL_Semantics_chainFrame KK a rho)))
         (CL_Term_Term_liftN KK Rb0 (LENGTH ws + LENGTH ihvals)) =
         CL_Semantics_interp L (CL_Semantics_consList ihvals (CL_Semantics_consList ws rho)) Rb0)
Proof
  rpt strip_tac >>
  drule CL_Model_interp_liftN_chainFrame >>
  disch_then (qspecl_then [‘KK’,‘a’,‘rho’,‘ws ++ ihvals’,‘Rb0’] mp_tac) >>
  simp[CL_Semantics_consList_append]
QED

(* Lean: ConLeche.Model.blockRecPdomsK  Model_Inductives_BlockRecPreRun.lean:286 *)
Definition CL_Model_blockRecPdomsK_def:
  (CL_Model_blockRecPdomsK : num -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_Name -> num) -> num -> CL_Term_Term list)
    (KK:num)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (psi:CL_Name -> num)
    (c:num) =
    CL_Model_liftDomsK KK 0 (CL_Model_blockRulePdomsAV acval envC p rs psi c)
End

(* Lean: ConLeche.Model.maxLevelEval  Model_Inductives_BlockRecPreRun.lean:313 *)
Definition CL_Model_maxLevelEval_def:
  (CL_Model_maxLevelEval : CL_Level list -> (CL_Name -> num) -> num) (us:CL_Level list) (psi:CL_Name -> num) =
    FOLDR (\x x1. MAX x x1) 0 (MAP (\(u:CL_Level). CL_Level_eval psi u) us)
End

(* Lean: ConLeche.Model.maxLevelEval_cons  Model_Inductives_BlockRecPreRun.lean:322 *)
Theorem CL_Model_maxLevelEval_cons:
  !(u:CL_Level) (us:CL_Level list) (psi:CL_Name -> num).
    CL_Model_maxLevelEval (u :: us) psi = MAX (CL_Level_eval psi u) (CL_Model_maxLevelEval us psi)
Proof
  simp[CL_Model_maxLevelEval_def]
QED

(* Lean: ConLeche.Model.exists_uniform_univ  Model_Inductives_BlockRecPreRun.lean:325 *)
Theorem CL_Model_exists_uniform_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (g:(CL_Name -> num) -> num -> (num -> 'V) -> 'V).
       (!(c:num).
          c < n ==>
          (?(u:CL_Level).
             !(psi:CL_Name -> num) (rho:num -> 'V).
               L.Mem (g psi c rho) (CL_SetTheory_univ L (CL_Level_eval psi u)))) ==>
       (?(us:CL_Level list).
          !(c:num).
            c < n ==>
            (!(psi:CL_Name -> num) (rho:num -> 'V).
               L.Mem (g psi c rho) (CL_SetTheory_univ L (CL_Model_maxLevelEval us psi)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Induct_on ‘n’ >-
    (strip_tac >> qexists_tac ‘[]’ >> simp[]) >>
  strip_tac >>
  ‘?us. !c. c < n ==> !psi rho. L.Mem (g psi c rho) (CL_SetTheory_univ L (CL_Model_maxLevelEval us psi))’
    by (first_x_assum match_mp_tac >> rpt strip_tac >> first_x_assum (qspec_then ‘c’ mp_tac) >> simp[]) >>
  qpat_x_assum ‘!c. c < SUC n ==> _’ (qspec_then ‘n’ mp_tac) >> simp[] >> strip_tac >>
  qexists_tac ‘u :: us’ >> rpt strip_tac >>
  simp[CL_Model_maxLevelEval_cons] >>
  ‘c < n \/ c = n’ by decide_tac
  >- (‘CL_SetTheory_Subset L (CL_SetTheory_univ L (CL_Model_maxLevelEval us psi)) (CL_SetTheory_univ L (MAX (CL_Level_eval psi u) (CL_Model_maxLevelEval us psi)))’
        by (irule CL_SetTheory_univ_mono >> simp[]) >>
      gvs[CL_SetTheory_Subset_def])
  >- (gvs[] >>
      ‘CL_SetTheory_Subset L (CL_SetTheory_univ L (CL_Level_eval psi u)) (CL_SetTheory_univ L (MAX (CL_Level_eval psi u) (CL_Model_maxLevelEval us psi)))’
        by (irule CL_SetTheory_univ_mono >> simp[]) >>
      gvs[CL_SetTheory_Subset_def])
QED
