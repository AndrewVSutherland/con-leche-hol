Theory Frag_Lib_5
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4

(* Lean: Fragment.SetLib.lamV_eta  Lib.lean:625 *)
Theorem SetLib_lamV_eta:
  !(L : 'V lib) A f B. SetLib L ==>
    (L.Mem f (SetLib_piV L A B) ==> (!x. L.Mem x A ==> SetLib_IsTy L (B x)) ==>
      SetLib_lamV L A (\x. L.app f x) = f)
Proof
  rpt strip_tac >> Cases_on `f = L.pt`
  >- (gvs[] >> irule SetLib_lamV_eq_pt >> simp[] >>
      fs[SetLib_def] >> metis_tac[]) >>
  `L.Mem f (L.piSet A B)` by metis_tac[SetLib_mem_piSet_of_mem_piV] >>
  `~SetLib_propB L A B` by
    (CCONTR_TAC >> fs[SetLib_piV_def] >> metis_tac[SetLib_eq_pt_of_mem_piR_true]) >>
  `?x. L.Mem x A /\ ~L.Mem (B x) (L.univv 0)` by
    (fs[SetLib_propB_def] >> metis_tac[]) >>
  `SetLib_Strict L (B x)` by metis_tac[SetLib_IsTy_def] >>
  `L.Mem (L.app f x) (B x)` by (fs[SetLib_def] >> metis_tac[]) >>
  `L.app f x <> L.pt` by metis_tac[SetLib_ne_pt_of_mem_strict] >>
  `SetLib_lamV L A (\x. L.app f x) <> L.pt` by
    (irule SetLib_lamV_ne_pt_of >> simp[] >> metis_tac[]) >>
  `SetLib_lamV L A (\x. L.app f x) = L.graph (\x. L.app f x) A` by
    metis_tac[SetLib_lamV_eq_graph] >>
  simp[] >> fs[SetLib_def] >> metis_tac[]
QED

Theorem SetLib_5_univ_mono[local]:
  !(L : 'V lib) m n x. SetLib L ==> m <= n ==>
    L.Mem x (L.univv m) ==> L.Mem x (L.univv n)
Proof
  rw[SetLib_def] >>
  qpat_x_assum `!m n x. m <= n ==> _` (qspecl_then [`m`, `n`, `x`] mp_tac) >>
  simp[]
QED

(* Lean: Fragment.SetLib.piV_mem_typeU  Lib.lean:646 *)
Theorem SetLib_piV_mem_typeU:
  !(L : 'V lib) u v A B. SetLib L ==>
    (L.Mem A (SetLib_typeU L u) ==>
      (!x. L.Mem x A ==> L.Mem (B x) (SetLib_typeU L v)) ==>
      L.Mem (SetLib_piV L A B) (SetLib_typeU L (Level_imaxNat u v)))
Proof
  rpt strip_tac >> Cases_on `v = 0`
  >- (`Level_imaxNat u v = 0` by simp[Level_imaxNat_eq_zero_iff] >>
      `SetLib_propB L A B` by
        (fs[SetLib_propB_def, SetLib_typeU_def]) >>
      simp[SetLib_piV_def, SetLib_typeU_def, SetLib_piR_true_mem_univ_zero]) >>
  `Level_imaxNat u v = MAX u v` by simp[Level_imaxNat_of_ne_zero] >>
  `MAX u v <> 0` by simp[MAX_EQ_0] >>
  simp[SetLib_mem_typeU_pos, SetLib_IsTy_piV] >>
  rw[SetLib_piV_def] >> Cases_on `SetLib_propB L A B` >> simp[]
  >- (irule SetLib_5_univ_mono >> simp[] >> qexists_tac `0` >>
      simp[SetLib_piR_true_mem_univ_zero]) >>
  irule SetLib_piR_false_mem_univ >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule SetLib_5_univ_mono >> simp[] >> qexists_tac `v` >>
      simp[MAX_LE, LESS_EQ_REFL] >> metis_tac[SetLib_mem_univ_of_mem_typeU]) >>
  irule SetLib_5_univ_mono >> simp[] >> qexists_tac `u` >>
  simp[MAX_LE, LESS_EQ_REFL] >> metis_tac[SetLib_mem_univ_of_mem_typeU]
QED

(* Lean: Fragment.SetLib.eq_pt_of_mem_piV  Lib.lean:668 *)
Theorem SetLib_eq_pt_of_mem_piV:
  !(L : 'V lib) A f B. SetLib L ==>
    ((!x. L.Mem x A ==> !y. L.Mem y (B x) ==> y = L.pt) ==>
      L.Mem f (SetLib_piV L A B) ==> f = L.pt)
Proof
  rpt strip_tac >>
  `SetLib_propB L A B` by
    (rw[SetLib_propB_def] >> fs[SetLib_def] >>
     qpat_x_assum `!TT. L.Mem TT (L.univv 0) <=> _`
       (qspec_then `B x` mp_tac) >> metis_tac[]) >>
  fs[SetLib_piV_def] >> metis_tac[SetLib_eq_pt_of_mem_piR_true]
QED
