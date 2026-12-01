Theory CL3_SetModel_Value_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Basic CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3
  CLT_SetModel_Value CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetModel_Ops CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Natrec CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Empty
  CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Basic_1 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Univ_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.natSuccV_app  SetModel_Value.lean:55 *)
Theorem CL_SetModel_natSuccV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:'V).
       L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_app L (CL_SetModel_natSuccV L) n = CL_SetTheory_natsucc L n)
Proof
  simp [CL_SetModel_natSuccV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.natsucc_ne_pt  SetModel_Value.lean:58 *)
Theorem CL_SetModel_natsucc_ne_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:'V). L.Mem n (CL_SetTheory_omega L) ==> CL_SetTheory_natsucc L n <> CL_SetTheory_pt L)
Proof
  metis_tac [CL_SetTheory_natsucc_mem, CL_SetTheory_pt_not_mem_omega]
QED

(* Lean: ConLeche.SetModel.natSuccV_eq_lamR  SetModel_Value.lean:62 *)
Theorem CL_SetModel_natSuccV_eq_lamR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    CL_SetModel_natSuccV L = CL_SetModel_lamR L 1 (CL_SetTheory_omega L) (CL_SetTheory_natsucc L)
Proof
  rw [CL_SetModel_natSuccV_def] >>
  irule CL_SetModel_lamV_eq_pos >> simp [] >>
  metis_tac [CL_SetTheory_natzero_mem, CL_SetModel_natsucc_ne_pt]
QED

(* Lean: ConLeche.SetModel.natSuccV_mem  SetModel_Value.lean:66 *)
Theorem CL_SetModel_natSuccV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    L.Mem (CL_SetModel_natSuccV L)
      (CL_SetModel_piR L 1 (CL_SetTheory_omega L) (\(x:'V). CL_SetTheory_omega L))
Proof
  rw [CL_SetModel_natSuccV_eq_lamR] >>
  irule CL_SetModel_lamR_mem >> simp [CL_SetTheory_natsucc_mem]
QED

(* Lean: ConLeche.SetModel.natSuccV_memV  SetModel_Value.lean:69 *)
Theorem CL_SetModel_natSuccV_memV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    L.Mem (CL_SetModel_natSuccV L)
      (CL_SetModel_piV L (CL_SetTheory_omega L) (\(x:'V). CL_SetTheory_omega L))
Proof
  rw [CL_SetModel_natSuccV_def] >>
  irule CL_SetModel_lamV_mem >>
  simp [CL_SetTheory_natsucc_mem, CL_SetTheory_IsTy_omega]
QED

(* Lean: ConLeche.SetModel.natMotive_apply  SetModel_Value.lean:88 *)
Theorem CL_SetModel_natMotive_apply:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:'V) (n:'V).
       L.Mem M (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem n (CL_SetTheory_omega L) ==>
       L.Mem (CL_SetTheory_app L M n) (CL_SetTheory_univ L u))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `CL_SetTheory_omega L`, `M`, `n`,
               `\x. CL_SetTheory_univ L u`] mp_tac CL_SetModel_app_mem_piV >>
  fs [CL_SetModel_natMotiveSpace_def]
QED

(* Lean: ConLeche.SetModel.natStep_apply  SetModel_Value.lean:92 *)
Theorem CL_SetModel_natStep_apply:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(M:'V) (s:'V).
       L.Mem s (CL_SetModel_natStepSpace L M) ==>
       (!(k:'V).
          L.Mem k (CL_SetTheory_omega L) ==>
          (!(ih:'V).
             L.Mem ih (CL_SetTheory_app L M k) ==>
             L.Mem (CL_SetTheory_app L (CL_SetTheory_app L s k) ih)
               (CL_SetTheory_app L M (CL_SetTheory_natsucc L k)))))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_app L s k)
     (CL_SetModel_piV L (CL_SetTheory_app L M k)
        (\x. CL_SetTheory_app L M (CL_SetTheory_natsucc L k)))` by
    (qspecl_then [`L`, `CL_SetTheory_omega L`, `s`, `k`,
                  `\n. CL_SetModel_piV L (CL_SetTheory_app L M n)
                        (\x. CL_SetTheory_app L M (CL_SetTheory_natsucc L n))`]
       mp_tac CL_SetModel_app_mem_piV >> fs [CL_SetModel_natStepSpace_def]) >>
  qspecl_then [`L`, `CL_SetTheory_app L M k`, `CL_SetTheory_app L s k`, `ih`,
               `\x. CL_SetTheory_app L M (CL_SetTheory_natsucc L k)`]
    mp_tac CL_SetModel_app_mem_piV >> simp []
QED

(* Lean: ConLeche.SetModel.natRecV_mem_fibre  SetModel_Value.lean:100 *)
Theorem CL_SetModel_natRecV_mem_fibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(M:'V) (z:'V) (s:'V) (n:'V).
       L.Mem z (CL_SetTheory_app L M (CL_SetTheory_natzero L)) ==>
       L.Mem s (CL_SetModel_natStepSpace L M) ==>
       L.Mem n (CL_SetTheory_omega L) ==>
       L.Mem (CL_SetTheory_natrec L z s n) (CL_SetTheory_app L M n))
Proof
  rpt strip_tac >>
  irule CL_SetTheory_natrec_mem >>
  simp [] >> metis_tac [CL_SetModel_natStep_apply]
QED

(* Lean: ConLeche.SetModel.natRecV_app  SetModel_Value.lean:105 *)
Theorem CL_SetModel_natRecV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:'V) (z:'V) (s:'V) (n:'V).
       L.Mem M (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem z (CL_SetTheory_app L M (CL_SetTheory_natzero L)) ==>
       L.Mem s (CL_SetModel_natStepSpace L M) ==>
       L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_natRecV L u) M) z) s)
         n =
         CL_SetTheory_natrec L z s n)
Proof
  rpt strip_tac >>
  simp [CL_SetModel_natRecV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.natRecV_mem  SetModel_Value.lean:112 *)
Theorem CL_SetModel_natRecV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num).
       L.Mem (CL_SetModel_natRecV L u)
         (CL_SetModel_piV L (CL_SetModel_natMotiveSpace L u)
            (\(M:'V).
               CL_SetModel_piV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                 (\(x:'V).
                    CL_SetModel_piV L (CL_SetModel_natStepSpace L M)
                      (\(x1:'V). CL_SetModel_piV L (CL_SetTheory_omega L) (\(n:'V). CL_SetTheory_app L M n))))))
Proof
  rw [CL_SetModel_natRecV_def] >>
  rpt (irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  metis_tac [CL_SetModel_natRecV_mem_fibre, CL_SetModel_natMotive_apply,
             CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.SetModel.psigmaFibre_apply  SetModel_Value.lean:130 *)
Theorem CL_SetModel_psigmaFibre_apply:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V) (B:'V) (a:'V).
       L.Mem B (CL_SetModel_psigmaFibreSpace L v A) ==>
       L.Mem a A ==>
       L.Mem (CL_SetTheory_app L B a) (CL_SetTheory_univ L v))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `A`, `B`, `a`, `\x. CL_SetTheory_univ L v`]
    mp_tac CL_SetModel_app_mem_piV >> fs [CL_SetModel_psigmaFibreSpace_def]
QED

(* Lean: ConLeche.SetModel.lamR_mem_psigmaFibreSpace  SetModel_Value.lean:134 *)
Theorem CL_SetModel_lamR_mem_psigmaFibreSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V) (x:'V) (FF:'V -> 'V).
       L.Mem x A ==>
       (!(y:'V). L.Mem y A ==> L.Mem (FF y) (CL_SetTheory_univ L v)) ==>
       L.Mem (CL_SetModel_lamR L (v + 1) A FF) (CL_SetModel_psigmaFibreSpace L v A))
Proof
  rw [CL_SetModel_psigmaFibreSpace_def] >>
  `CL_SetModel_piV L A (\y. CL_SetTheory_univ L v) =
   CL_SetModel_piR L (v + 1) A (\y. CL_SetTheory_univ L v)` by
    (irule CL_SetModel_piV_univ_eq_pos >> simp [] >> metis_tac []) >>
  pop_assum SUBST1_TAC >> irule CL_SetModel_lamR_mem >> simp []
QED

(* Lean: ConLeche.SetModel.lamV_mem_psigmaFibreSpace  SetModel_Value.lean:141 *)
Theorem CL_SetModel_lamV_mem_psigmaFibreSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V) (FF:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (FF x) (CL_SetTheory_univ L v)) ==>
       L.Mem (CL_SetModel_lamV L A FF) (CL_SetModel_psigmaFibreSpace L v A))
Proof
  rw [CL_SetModel_psigmaFibreSpace_def] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_IsTy_univ]
QED

(* Lean: ConLeche.SetModel.lamV_empty_mem_psigmaFibreSpace  SetModel_Value.lean:146 *)
Theorem CL_SetModel_lamV_empty_mem_psigmaFibreSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num) (A:'V).
       L.Mem (CL_SetModel_lamV L A (\(x:'V). CL_SetTheory_empty L)) (CL_SetModel_psigmaFibreSpace L v A))
Proof
  rw [] >> irule CL_SetModel_lamV_mem_psigmaFibreSpace >>
  simp [CL_SetTheory_empty_mem_univ]
QED
