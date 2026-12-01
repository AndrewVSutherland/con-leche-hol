Theory CL3_Semantics_Inductives_HoleMono_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL_SetTheory_Core_1 CLT_SetModel_Ops CL_Semantics_Interp_1
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CL3_Semantics_NoBVar_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Interp_1
  CL3_Semantics_Inductives_HoleMono_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.MonoOn  Semantics_Inductives_HoleMono.lean:67 *)
Definition CL_Semantics_MonoOn_def:
  (CL_Semantics_MonoOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (a:CL_Term_Term) <=>
    !(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' ==> CL_SetTheory_Subset L (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho' a)
End

(* Lean: ConLeche.Semantics.ConstOn  Semantics_Inductives_HoleMono.lean:71 *)
Definition CL_Semantics_ConstOn_def:
  (CL_Semantics_ConstOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (a:CL_Term_Term) <=>
    !(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' ==> CL_Semantics_interp L rho a = CL_Semantics_interp L rho' a
End

(* Lean: ConLeche.Semantics.FrameRel.under  Semantics_Inductives_HoleMono.lean:77 *)
Definition CL_Semantics_FrameRel_under_def:
  (CL_Semantics_FrameRel_under : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (A:CL_Term_Term)
    (sigma:num -> 'V)
    (sigma':num -> 'V) =
    ?(x:'V) (rho:num -> 'V) (rho':num -> 'V).
      sigma = CL_Semantics_cons x rho /\
      sigma' = CL_Semantics_cons x rho' /\
      R rho rho' /\
      L.Mem x (CL_Semantics_interp L rho A)
End

(* Lean: ConLeche.Semantics.FrameRel.underTele  Semantics_Inductives_HoleMono.lean:82 *)
Definition CL_Semantics_FrameRel_underTele_def:
  (CL_Semantics_FrameRel_underTele : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    [] =
    R /\
  (CL_Semantics_FrameRel_underTele : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Semantics_FrameRel_underTele L (CL_Semantics_FrameRel_under L R FF) Fs
End

(* Lean: ConLeche.Semantics.FrameRel.AgreesOff  Semantics_Inductives_HoleMono.lean:87 *)
Definition CL_Semantics_FrameRel_AgreesOff_def:
  (CL_Semantics_FrameRel_AgreesOff : ((num -> 'V) -> (num -> 'V) -> bool) -> (num -> bool) -> bool)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (P:num -> bool) <=>
    !(rho:num -> 'V) (rho':num -> 'V). R rho rho' ==> CL_Semantics_AgreeOff P rho rho'
End

(* Lean: ConLeche.Semantics.FrameRel.AgreesOff.under  Semantics_Inductives_HoleMono.lean:91 *)
Theorem CL_Semantics_FrameRel_AgreesOff_under:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (P:num -> bool).
       CL_Semantics_FrameRel_AgreesOff R P ==>
       (!(A:CL_Term_Term).
          CL_Semantics_FrameRel_AgreesOff (CL_Semantics_FrameRel_under L R A) (CL_Semantics_shiftP P)))
Proof
  rw [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_FrameRel_under_def]
  >> metis_tac [CL_Semantics_agreeOff_cons]
QED

(* Lean: ConLeche.Semantics.FrameRel.underTele_consList  Semantics_Inductives_HoleMono.lean:96 *)
Theorem CL_Semantics_FrameRel_underTele_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (rho:num -> 'V) (rho':num -> 'V) (Fs:CL_Term_Term list) (ass:'V list).
       R rho rho' ==>
       CL_Semantics_SpineFit L rho Fs ass ==>
       CL_Semantics_FrameRel_underTele L R Fs (CL_Semantics_consList ass rho)
         (CL_Semantics_consList ass rho'))
Proof
  gen_tac >> disch_tac >> rpt gen_tac
  >> qid_spec_tac `ass` >> qid_spec_tac `rho'` >> qid_spec_tac `rho`
  >> qid_spec_tac `R` >> Induct_on `Fs`
  >> rpt gen_tac >> Cases_on `ass`
  >> rw [CL_Semantics_FrameRel_underTele_def, CL_Semantics_consList_def,
         CL_Semantics_SpineFit_def]
  >> first_x_assum irule
  >> simp [CL_Semantics_FrameRel_under_def]
  >> metis_tac []
QED

(* Lean: ConLeche.Semantics.ConstOn.monoOn  Semantics_Inductives_HoleMono.lean:111 *)
Theorem CL_Semantics_ConstOn_monoOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (a:CL_Term_Term).
       CL_Semantics_ConstOn L R a ==> CL_Semantics_MonoOn L R a)
Proof
  rw [CL_Semantics_ConstOn_def, CL_Semantics_MonoOn_def]
  >> metis_tac [CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.Semantics.ConstOn.of_noBVar  Semantics_Inductives_HoleMono.lean:115 *)
Theorem CL_Semantics_ConstOn_of_noBVar:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (P:num -> bool).
       CL_Semantics_FrameRel_AgreesOff R P ==>
       (!(a:CL_Term_Term). CL_Semantics_NoBVar P a ==> CL_Semantics_ConstOn L R a))
Proof
  rw [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_ConstOn_def]
  >> metis_tac [CL_Semantics_interp_congr_noBVar]
QED

(* Lean: ConLeche.Semantics.MonoOn.of_eqOn  Semantics_Inductives_HoleMono.lean:120 *)
Theorem CL_Semantics_MonoOn_of_eqOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (Q:(num -> 'V) -> bool).
       (!(rho:num -> 'V) (rho':num -> 'V). R rho rho' ==> Q rho /\ Q rho') ==>
       (!(a:CL_Term_Term) (b:CL_Term_Term).
          (!(rho:num -> 'V). Q rho ==> CL_Semantics_interp L rho a = CL_Semantics_interp L rho b) ==>
          CL_Semantics_MonoOn L R b ==>
          CL_Semantics_MonoOn L R a))
Proof
  rw [CL_Semantics_MonoOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.MonoOn.pi  Semantics_Inductives_HoleMono.lean:130 *)
Theorem CL_Semantics_MonoOn_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (A:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_ConstOn L R A ==>
       CL_Semantics_MonoOn L (CL_Semantics_FrameRel_under L R A) B ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          R rho rho' ==>
          (!(x:'V).
             L.Mem x (CL_Semantics_interp L rho A) ==>
             CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)) /\
          (!(x:'V).
             L.Mem x (CL_Semantics_interp L rho' A) ==>
             CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho') B))) ==>
       CL_Semantics_MonoOn L R (CL_Term_Term_pi A B))
Proof
  rw [CL_Semantics_MonoOn_def, CL_Semantics_ConstOn_def, CL_Semantics_interp_pi]
  >> `CL_Semantics_interp L rho' A = CL_Semantics_interp L rho A` by metis_tac []
  >> pop_assum SUBST1_TAC
  >> irule CL_SetModel_piV_subset_mono
  >> simp [] >> rpt conj_tac >> rw []
  >> fs [CL_Semantics_FrameRel_under_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.HoleOn  Semantics_Inductives_HoleMono.lean:146 *)
Definition CL_Semantics_HoleOn_def:
  (CL_Semantics_HoleOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> num -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (h:num)
    (n:num) <=>
    !(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' ==>
      (!(ass:'V list).
         LENGTH ass = n ==>
         CL_SetTheory_Subset L (FOLDL (CL_SetTheory_app L) (rho h) ass)
           (FOLDL (CL_SetTheory_app L) (rho' h) ass))
End

(* Lean: ConLeche.Semantics.HoleOn.under  Semantics_Inductives_HoleMono.lean:152 *)
Theorem CL_Semantics_HoleOn_under:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (h:num) (n:num).
       CL_Semantics_HoleOn L R h n ==>
       (!(A:CL_Term_Term). CL_Semantics_HoleOn L (CL_Semantics_FrameRel_under L R A) (h + 1) n))
Proof
  rw [CL_Semantics_HoleOn_def, CL_Semantics_FrameRel_under_def,
      GSYM ADD1, CL_Semantics_cons_def]
  >> fs [GSYM ADD1, CL_Semantics_cons_def]
  >> metis_tac []
QED

(* Lean: ConLeche.Semantics.MonoOn.holeApp  Semantics_Inductives_HoleMono.lean:158 *)
Theorem CL_Semantics_MonoOn_holeApp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (h:num) (es:CL_Term_Term list).
       CL_Semantics_HoleOn L R h (LENGTH es) ==>
       (!(e:CL_Term_Term). MEM e es ==> CL_Semantics_ConstOn L R e) ==>
       CL_Semantics_MonoOn L R (CL_Term_Term_mkAppN (CL_Term_Term_bvar h) es))
Proof
  rw [CL_Semantics_MonoOn_def, CL_Semantics_interp_mkAppN_foldl,
      CL_Semantics_interp_bvar, CL_Semantics_HoleOn_def, CL_Semantics_ConstOn_def]
  >> `MAP (CL_Semantics_interp L rho) es = MAP (CL_Semantics_interp L rho') es`
       by (irule MAP_CONG >> metis_tac [])
  >> pop_assum SUBST1_TAC
  >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Semantics.TeleMonoOn  Semantics_Inductives_HoleMono.lean:172 *)
Definition CL_Semantics_TeleMonoOn_def:
  ((CL_Semantics_TeleMonoOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     _
     [] <=>
     T) /\
  ((CL_Semantics_TeleMonoOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_Semantics_MonoOn L R FF /\ CL_Semantics_TeleMonoOn L (CL_Semantics_FrameRel_under L R FF) Fs)
End

(* Lean: ConLeche.Semantics.spineFit_mono  Semantics_Inductives_HoleMono.lean:177 *)
Theorem CL_Semantics_spineFit_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (Fs:CL_Term_Term list).
       CL_Semantics_TeleMonoOn L R Fs ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          R rho rho' ==>
          (!(ass:'V list). CL_Semantics_SpineFit L rho Fs ass ==> CL_Semantics_SpineFit L rho' Fs ass)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> qid_spec_tac `R` >> Induct_on `Fs`
  >> rw [CL_Semantics_TeleMonoOn_def] >> Cases_on `ass`
  >> gvs [CL_Semantics_SpineFit_def]
  >> rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons a rho') Fs ass`
  >> `CL_Semantics_FrameRel_under L R h (CL_Semantics_cons a rho)
        (CL_Semantics_cons a rho')` by (simp [CL_Semantics_FrameRel_under_def] >> metis_tac [])
  >> fs [CL_Semantics_MonoOn_def, CL_SetTheory_Subset_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.NoBVarTele  Semantics_Inductives_HoleMono.lean:189 *)
Definition CL_Semantics_NoBVarTele_def:
  ((CL_Semantics_NoBVarTele : (num -> bool) -> CL_Term_Term list -> bool) _ [] <=> T) /\
  ((CL_Semantics_NoBVarTele : (num -> bool) -> CL_Term_Term list -> bool) (P:num -> bool)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_Semantics_NoBVar P FF /\ CL_Semantics_NoBVarTele (CL_Semantics_shiftP P) Fs)
End
