Theory CL3_SetModel_Value_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3
  CLT_SetTheory_Derive_Sigma CLT_SetModel_Ops CLT_SetTheory_Core CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_1 CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Quot
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Empty_1 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Univ_1
  CL3_SetTheory_Derive_Quot_1 CL3_SetTheory_Derive_Pt_1 CL3_SetModel_Value_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.psigmaV_app  SetModel_Value.lean:158 *)
Theorem CL_SetModel_psigmaV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (B:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem B (CL_SetModel_psigmaFibreSpace L v A) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_psigmaV L u v) A) B =
         CL_SetTheory_sigmaSet L (MAX u v) A (\(x:'V). CL_SetTheory_app L B x))
Proof
  rw [CL_SetModel_psigmaV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.psigmaV_mem  SetModel_Value.lean:163 *)
Theorem CL_SetModel_psigmaV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num).
       L.Mem (CL_SetModel_psigmaV L u v)
         (CL_SetModel_piV L (CL_SetTheory_univ L u)
            (\(A:'V).
               CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L v A)
                 (\(x:'V). CL_SetTheory_univ L (MAX u v)))))
Proof
  rw [CL_SetModel_psigmaV_def] >>
  rpt (irule CL_SetModel_lamV_mem >> rw []) >>
  simp [CL_SetModel_IsTy_piV, CL_SetTheory_IsTy_univ] >>
  irule CL_SetTheory_sigma_mem_univ >>
  rw [] >> metis_tac [CL_SetModel_psigmaFibre_apply]
QED

(* Lean: ConLeche.SetModel.psigmaV_eq_lamR  SetModel_Value.lean:171 *)
Theorem CL_SetModel_psigmaV_eq_lamR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num).
       CL_SetModel_psigmaV L u v =
         CL_SetModel_lamR L (MAX u v + 1) (CL_SetTheory_univ L u)
           (\(A:'V).
              CL_SetModel_lamR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v A)
                (\(B:'V). CL_SetTheory_sigmaSet L (MAX u v) A (\(x:'V). CL_SetTheory_app L B x))))
Proof
  rpt strip_tac >>
  sg `!A. L.Mem A (CL_SetTheory_univ L u) ==>
    CL_SetModel_lamV L (CL_SetModel_psigmaFibreSpace L v A)
      (\B. CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x)) =
    CL_SetModel_lamR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v A)
      (\B. CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x))`
  >- (rpt strip_tac >> irule CL_SetModel_lamV_eq_pos >>
      simp [] >>
      qexists_tac `CL_SetModel_lamV L A (\x. CL_SetTheory_empty L)` >>
      simp [CL_SetModel_lamV_empty_mem_psigmaFibreSpace] >>
      irule CL_SetTheory_ne_pt_of_mem_univ >>
      simp [] >> qexists_tac `MAX u v` >>
      irule CL_SetTheory_sigma_mem_univ >>
      rw [] >> metis_tac [CL_SetModel_psigmaFibre_apply, CL_SetModel_lamV_empty_mem_psigmaFibreSpace]) >>
  simp [CL_SetModel_psigmaV_def] >>
  irule EQ_TRANS >> qexists_tac `CL_SetModel_lamR L (MAX u v + 1) (CL_SetTheory_univ L u)
    (\A. CL_SetModel_lamV L (CL_SetModel_psigmaFibreSpace L v A)
      (\B. CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x)))` >> conj_tac
  >- (irule CL_SetModel_lamV_eq_pos >> simp [] >>
      qexists_tac `CL_SetTheory_empty L` >>
      simp [CL_SetTheory_empty_mem_univ, CL_SetModel_lamR_ne_pt]) >>
  irule CL_SetModel_lamR_congr >> simp []
QED

(* Lean: ConLeche.SetModel.psigmaMkV_app  SetModel_Value.lean:197 *)
Theorem CL_SetModel_psigmaMkV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (B:'V) (a:'V) (b:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem B (CL_SetModel_psigmaFibreSpace L v A) ==>
       L.Mem a A ==>
       L.Mem b (CL_SetTheory_app L B a) ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_psigmaMkV L u v) A) B) a)
         b =
         (if MAX u v = 0 then CL_SetTheory_pt L else CL_SetTheory_spair L a b))
Proof
  rw [CL_SetModel_psigmaMkV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.psigmaMkV_eq_pt  SetModel_Value.lean:203 *)
Theorem CL_SetModel_psigmaMkV_eq_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(u:num) (v:num). MAX u v = 0 ==> CL_SetModel_psigmaMkV L u v = CL_SetTheory_pt L)
Proof
  rw [CL_SetModel_psigmaMkV_def] >>
  rpt (irule CL_SetModel_lamV_eq_pt >> rw [])
QED

(* Lean: ConLeche.SetModel.psigmaMkV_mem  SetModel_Value.lean:208 *)
Theorem CL_SetModel_psigmaMkV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num).
       L.Mem (CL_SetModel_psigmaMkV L u v)
         (CL_SetModel_piV L (CL_SetTheory_univ L u)
            (\(A:'V).
               CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L v A)
                 (\(B:'V).
                    CL_SetModel_piV L A
                      (\(a:'V).
                         CL_SetModel_piV L (CL_SetTheory_app L B a)
                           (\(x:'V).
                              CL_SetTheory_sigmaSet L (MAX u v) A (\(x1:'V). CL_SetTheory_app L B x1)))))))
Proof
  rpt strip_tac >>
  sg `!A B. L.Mem A (CL_SetTheory_univ L u) ==>
    L.Mem B (CL_SetModel_psigmaFibreSpace L v A) ==>
    CL_SetTheory_IsTy L
      (CL_SetTheory_sigmaSet L (MAX u v) A (\x. CL_SetTheory_app L B x))`
  >- (rpt strip_tac >> irule CL_SetTheory_IsTy_of_mem_univ >>
      simp [] >> qexists_tac `MAX u v` >> irule CL_SetTheory_sigma_mem_univ >>
      rw [] >> metis_tac [CL_SetModel_psigmaFibre_apply]) >>
  Cases_on `MAX u v = 0` >> fs [CL_SetModel_psigmaMkV_def] >>
  rpt (irule CL_SetModel_lamV_mem >> rw []) >> simp [CL_SetModel_IsTy_piV] >>
  FIRST [irule CL_SetTheory_pt_mem_sigma >> rw [] >> metis_tac [],
         irule CL_SetTheory_spair_mem >> rw []]
QED

(* Lean: ConLeche.SetModel.quotV_app  SetModel_Value.lean:238 *)
Theorem CL_SetModel_quotV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L A) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R = CL_SetTheory_quotSet L u A R)
Proof
  rw [CL_SetModel_quotV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.quotMkV_app  SetModel_Value.lean:249 *)
Theorem CL_SetModel_quotMkV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (a:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L A) ==>
       L.Mem a A ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotMkV L u) A) R) a =
         CL_SetTheory_quotClass L u A R a)
Proof
  rw [CL_SetModel_quotMkV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.quotLiftR_app  SetModel_Value.lean:259 *)
Theorem CL_SetModel_quotLiftR_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (f:'V) (q:'V).
       L.Mem q (CL_SetTheory_quotSet L u A R) ==>
       CL_SetTheory_app L (CL_SetModel_quotLiftR L u A R f) q =
         CL_SetTheory_app L f (CL_SetTheory_qrep L u A R q))
Proof
  rw [CL_SetModel_quotLiftR_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.quotLiftR_mem  SetModel_Value.lean:263 *)
Theorem CL_SetModel_quotLiftR_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (f:'V) (B:'V).
       L.Mem f (CL_SetModel_piV L A (\(x:'V). B)) ==>
       CL_SetTheory_IsTy L B ==>
       L.Mem (CL_SetModel_quotLiftR L u A R f)
         (CL_SetModel_piV L (CL_SetTheory_quotSet L u A R) (\(x:'V). B)))
Proof
  rw [CL_SetModel_quotLiftR_def] >>
  irule CL_SetModel_lamV_mem >> rw [] >>
  `L.Mem (CL_SetTheory_qrep L u A R x) A` by metis_tac [CL_SetTheory_qrep_spec] >>
  drule_then (drule_then (qspec_then `CL_SetTheory_qrep L u A R x` mp_tac))
    CL_SetModel_app_mem_piV >> simp []
QED

(* Lean: ConLeche.SetModel.quotInv_of_mem  SetModel_Value.lean:275 *)
Theorem CL_SetModel_quotInv_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (R:'V) (f:'V) (h:'V).
       L.Mem h (CL_SetModel_quotInvSpace L A R f) ==>
       (!(a:'V) (b:'V).
          L.Mem a A ==>
          L.Mem b A ==>
          (?(w:'V). L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L R a) b)) ==>
          CL_SetTheory_app L f a = CL_SetTheory_app L f b))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  disch_then (qx_choose_then `wit` assume_tac) >>
  fs [CL_SetModel_quotInvSpace_def] >>
  qpat_x_assum `CL_SetTheory L` (fn st =>
    assume_tac st >>
    let val apply = MATCH_MP CL_SetModel_app_mem_piV st in
      qpat_x_assum `L.Mem h (CL_SetModel_piV L A _)`
        (qspec_then `a` mp_tac o MATCH_MP apply) >>
      simp [] >> strip_tac >>
      qpat_x_assum `L.Mem (CL_SetTheory_app L h a) (CL_SetModel_piV L A _)`
        (qspec_then `b` mp_tac o MATCH_MP apply) >>
      simp [] >> strip_tac >>
      qpat_x_assum `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L h a) b) (CL_SetModel_piV L _ _)`
        (qspec_then `wit` mp_tac o MATCH_MP apply)
    end) >>
  simp [] >> metis_tac [CL_SetTheory_eq_of_mem_eqv]
QED

(* Lean: ConLeche.SetModel.quotLiftV_app  SetModel_Value.lean:298 *)
Theorem CL_SetModel_quotLiftV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (R:'V) (B:'V) (f:'V) (h:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L A) ==>
       L.Mem B (CL_SetTheory_univ L v) ==>
       L.Mem f (CL_SetModel_piV L A (\(x:'V). B)) ==>
       L.Mem h (CL_SetModel_quotInvSpace L A R f) ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L
            (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotLiftV L u v) A) R) B)
            f)
         h =
         CL_SetModel_quotLiftR L u A R f)
Proof
  rw [CL_SetModel_quotLiftV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.quotLiftV_mem  SetModel_Value.lean:307 *)
Theorem CL_SetModel_quotLiftV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num).
       L.Mem (CL_SetModel_quotLiftV L u v)
         (CL_SetModel_piV L (CL_SetTheory_univ L u)
            (\(A:'V).
               CL_SetModel_piV L (CL_SetModel_relSpace L A)
                 (\(R:'V).
                    CL_SetModel_piV L (CL_SetTheory_univ L v)
                      (\(B:'V).
                         CL_SetModel_piV L (CL_SetModel_piV L A (\(x:'V). B))
                           (\(f:'V).
                              CL_SetModel_piV L (CL_SetModel_quotInvSpace L A R f)
                                (\(x:'V). CL_SetModel_piV L (CL_SetTheory_quotSet L u A R) (\(x1:'V). B))))))))
Proof
  rw [CL_SetModel_quotLiftV_def] >>
  rpt (irule CL_SetModel_lamV_mem >> rw []) >>
  simp [CL_SetModel_IsTy_piV] >>
  irule CL_SetModel_quotLiftR_mem >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.SetModel.piR_zero_empty  SetModel_Value.lean:326 *)
Theorem CL_SetModel_piR_zero_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:'V -> 'V). CL_SetModel_piR L 0 (CL_SetTheory_empty L) B = CL_SetTheory_unitSet L)
Proof
  rw [CL_SetModel_piR_zero, CL_SetTheory_not_mem_empty, CL_SetTheory_truthVal_eq_unitSet]
QED
