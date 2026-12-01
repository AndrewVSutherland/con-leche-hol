Theory CL3_Semantics_Skeleton_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Sigma CL_SetTheory_Basic_1
  CLT_SetTheory_Core CL_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sfst_mem_gen  Semantics_Skeleton.lean:119 *)
Theorem CL_Semantics_sfst_mem_gen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (p:'V) (Bf:'V -> 'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem p (CL_SetTheory_sigmaSet L (MAX u v) A Bf) ==>
       L.Mem (CL_SetTheory_sfst L p) A)
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`MAX u v`, `A`, `Bf`, `p`] mp_tac)
    CL_SetTheory_mem_sigma_elim >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> Cases_on `MAX u v = 0`
  >- (`u = 0` by fs [MAX_DEF] >>
      metis_tac [CL_SetTheory_mem_univ_zero, CL_SetTheory_sfst_pt]) >>
  metis_tac [CL_SetTheory_sfst_spair]
QED

(* Lean: ConLeche.Semantics.ssnd_mem_gen  Semantics_Skeleton.lean:131 *)
Theorem CL_Semantics_ssnd_mem_gen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (p:'V) (Bf:'V -> 'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       (!(x:'V). L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v)) ==>
       L.Mem p (CL_SetTheory_sigmaSet L (MAX u v) A Bf) ==>
       L.Mem (CL_SetTheory_ssnd L p) (Bf (CL_SetTheory_sfst L p)))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`MAX u v`, `A`, `Bf`, `p`] mp_tac)
    CL_SetTheory_mem_sigma_elim >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> Cases_on `MAX u v = 0`
  >- (`u = 0 /\ v = 0` by fs [MAX_DEF] >>
      `a = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_mem_univ_zero] >>
      `b = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_mem_univ_zero] >>
      metis_tac [CL_SetTheory_sfst_pt, CL_SetTheory_ssnd_pt]) >>
  metis_tac [CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair]
QED
