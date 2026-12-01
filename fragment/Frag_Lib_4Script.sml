Theory Frag_Lib_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3

(* Lean: Fragment.SetLib.propB_eq_true  Lib.lean:535 *)
Theorem SetLib_propB_eq_true:
  !(L : 'V lib) A B. SetLib L ==>
    (SetLib_propB L A B <=> !x. L.Mem x A ==> L.Mem (B x) (L.univv 0))
Proof
  simp[SetLib_propB_def]
QED

(* Lean: Fragment.SetLib.ptB_eq_true  Lib.lean:540 *)
Theorem SetLib_ptB_eq_true:
  !(L : 'V lib) A FF. SetLib L ==>
    (SetLib_ptB L A FF <=> !x. L.Mem x A ==> FF x = L.pt)
Proof
  simp[SetLib_ptB_def]
QED

(* Lean: Fragment.SetLib.propB_congr  Lib.lean:544 *)
Theorem SetLib_propB_congr:
  !(L : 'V lib) A B B'. SetLib L ==>
    ((!x. L.Mem x A ==> B x = B' x) ==> SetLib_propB L A B = SetLib_propB L A B')
Proof
  rw[SetLib_propB_def] >> eq_tac >> rw[] >>
  first_x_assum (qspec_then `x` mp_tac) >> metis_tac[]
QED

(* Lean: Fragment.SetLib.ptB_congr  Lib.lean:549 *)
Theorem SetLib_ptB_congr:
  !(L : 'V lib) A FF FF'. SetLib L ==>
    ((!x. L.Mem x A ==> FF x = FF' x) ==> SetLib_ptB L A FF = SetLib_ptB L A FF')
Proof
  rw[SetLib_ptB_def] >> eq_tac >> rw[] >>
  first_x_assum (qspec_then `x` mp_tac) >> metis_tac[]
QED

(* Lean: Fragment.SetLib.piV_congr  Lib.lean:554 *)
Theorem SetLib_piV_congr:
  !(L : 'V lib) A B B'. SetLib L ==>
    ((!x. L.Mem x A ==> B x = B' x) ==> SetLib_piV L A B = SetLib_piV L A B')
Proof
  rpt strip_tac >>
  `SetLib_propB L A B = SetLib_propB L A B'` by metis_tac[SetLib_propB_congr] >>
  simp[SetLib_piV_def] >> irule SetLib_piR_congr >> asm_rewrite_tac[]
QED

(* Lean: Fragment.SetLib.lamV_congr  Lib.lean:558 *)
Theorem SetLib_lamV_congr:
  !(L : 'V lib) A FF FF'. SetLib L ==>
    ((!x. L.Mem x A ==> FF x = FF' x) ==> SetLib_lamV L A FF = SetLib_lamV L A FF')
Proof
  rpt strip_tac >>
  `SetLib_ptB L A FF = SetLib_ptB L A FF'` by metis_tac[SetLib_ptB_congr] >>
  simp[SetLib_lamV_def] >> irule SetLib_lamR_congr >> asm_rewrite_tac[]
QED

(* Lean: Fragment.SetLib.app_lamV  Lib.lean:562 *)
Theorem SetLib_app_lamV:
  !(L : 'V lib) A a FF. SetLib L ==>
    (L.Mem a A ==> L.app (SetLib_lamV L A FF) a = FF a)
Proof
  rpt strip_tac >> Cases_on `SetLib_ptB L A FF` >>
  gvs[SetLib_lamV_def, SetLib_lamR_def, SetLib_ptB_def, SetLib_def] >>
  metis_tac[]
QED

(* Lean: Fragment.SetLib.lamV_eq_pt  Lib.lean:569 *)
Theorem SetLib_lamV_eq_pt:
  !(L : 'V lib) A FF. SetLib L ==>
    ((!x. L.Mem x A ==> FF x = L.pt) ==> SetLib_lamV L A FF = L.pt)
Proof
  simp[SetLib_lamV_def, SetLib_lamR_def, SetLib_ptB_def]
QED

(* Lean: Fragment.SetLib.lamV_eq_graph  Lib.lean:573 *)
Theorem SetLib_lamV_eq_graph:
  !(L : 'V lib) A FF. SetLib L ==>
    (SetLib_lamV L A FF <> L.pt ==> SetLib_lamV L A FF = L.graph FF A)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `SetLib_ptB L A FF` >>
  simp[SetLib_lamV_def, SetLib_lamR_def]
QED

(* Lean: Fragment.SetLib.lamV_ne_pt_of  Lib.lean:580 *)
Theorem SetLib_lamV_ne_pt_of:
  !(L : 'V lib) A FF x. SetLib L ==>
    (L.Mem x A ==> FF x <> L.pt ==> SetLib_lamV L A FF <> L.pt)
Proof
  rpt strip_tac >> Cases_on `SetLib_ptB L A FF` >>
  gvs[SetLib_lamV_def, SetLib_lamR_def, SetLib_ptB_def, SetLib_def] >>
  metis_tac[]
QED

(* Lean: Fragment.SetLib.IsTy_piV  Lib.lean:588 *)
Theorem SetLib_IsTy_piV:
  !(L : 'V lib) A B. SetLib L ==>
    (SetLib_IsTy L (SetLib_piV L A B))
Proof
  simp[SetLib_piV_def, SetLib_IsTy_piR]
QED

(* Lean: Fragment.SetLib.mem_piSet_of_mem_piV  Lib.lean:590 *)
Theorem SetLib_mem_piSet_of_mem_piV:
  !(L : 'V lib) A f B. SetLib L ==>
    (L.Mem f (SetLib_piV L A B) ==> f <> L.pt ==> L.Mem f (L.piSet A B))
Proof
  rpt strip_tac >> Cases_on `SetLib_propB L A B` >>
  gvs[SetLib_piV_def] >>
  metis_tac[SetLib_eq_pt_of_mem_piR_true, SetLib_piR_def]
QED

(* Lean: Fragment.SetLib.app_mem_piV  Lib.lean:599 *)
Theorem SetLib_app_mem_piV:
  !(L : 'V lib) A f a B. SetLib L ==>
    (L.Mem f (SetLib_piV L A B) ==> L.Mem a A ==> L.Mem (L.app f a) (B a))
Proof
  rw[SetLib_piV_def] >>
  qspecl_then [`L`, `SetLib_propB L A B`, `A`, `f`, `a`, `B`] mp_tac
    SetLib_app_mem_piR >> asm_rewrite_tac[]
QED

(* Lean: Fragment.SetLib.lamV_mem  Lib.lean:603 *)
Theorem SetLib_lamV_mem:
  !(L : 'V lib) A FF B. SetLib L ==>
    ((!x. L.Mem x A ==> L.Mem (FF x) (B x)) ==>
      (!x. L.Mem x A ==> SetLib_IsTy L (B x)) ==>
      L.Mem (SetLib_lamV L A FF) (SetLib_piV L A B))
Proof
  rpt strip_tac >> Cases_on `SetLib_propB L A B`
  >- (`!x. L.Mem x A ==> L.Mem (B x) (L.univv 0)` by fs[SetLib_propB_def] >>
      `SetLib_lamV L A FF = L.pt` by
        (irule SetLib_lamV_eq_pt >> asm_simp_tac std_ss [] >>
         rw[] >> metis_tac[SetLib_eq_pt_of_mem_univ_zero]) >>
      simp[SetLib_piV_def, SetLib_piR_def, SetLib_piProp_def] >>
      irule SetLib_pt_mem_truthVal >> asm_simp_tac std_ss [] >>
      rw[] >> metis_tac[SetLib_eq_one_of_mem_univ_zero]) >>
  `?x. L.Mem x A /\ ~L.Mem (B x) (L.univv 0)` by
    (fs[SetLib_propB_def] >> metis_tac[]) >>
  `SetLib_Strict L (B x)` by metis_tac[SetLib_IsTy_def] >>
  `FF x <> L.pt` by metis_tac[SetLib_ne_pt_of_mem_strict] >>
  `SetLib_lamV L A FF = L.graph FF A` by
    metis_tac[SetLib_lamV_eq_graph, SetLib_lamV_ne_pt_of] >>
  simp[SetLib_piV_def, SetLib_piR_def] >> fs[SetLib_def] >> metis_tac[]
QED
