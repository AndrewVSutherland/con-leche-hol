Theory Frag_Lib_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1

(* Lean: Fragment.SetLib.mem_truthVal  Lib.lean:145 *)
Theorem SetLib_mem_truthVal:
  !(L : 'V lib) p z. SetLib L ==>
    (L.Mem z (SetLib_truthVal L p) <=> z = L.pt /\ p)
Proof
  rw[SetLib_truthVal_def, SetLib_def]
QED

(* Lean: Fragment.SetLib.pt_mem_truthVal  Lib.lean:149 *)
Theorem SetLib_pt_mem_truthVal:
  !(L : 'V lib) p. SetLib L ==>
    (p ==> L.Mem L.pt (SetLib_truthVal L p))
Proof
  simp[SetLib_mem_truthVal]
QED

(* Lean: Fragment.SetLib.of_mem_truthVal  Lib.lean:152 *)
Theorem SetLib_of_mem_truthVal:
  !(L : 'V lib) p z. SetLib L ==>
    (L.Mem z (SetLib_truthVal L p) ==> p)
Proof
  simp[SetLib_mem_truthVal]
QED

(* Lean: Fragment.SetLib.eq_pt_of_mem_truthVal  Lib.lean:155 *)
Theorem SetLib_eq_pt_of_mem_truthVal:
  !(L : 'V lib) p z. SetLib L ==>
    (L.Mem z (SetLib_truthVal L p) ==> z = L.pt)
Proof
  simp[SetLib_mem_truthVal]
QED

(* Lean: Fragment.SetLib.truthVal_mem_univ_zero  Lib.lean:158 *)
Theorem SetLib_truthVal_mem_univ_zero:
  !(L : 'V lib) p. SetLib L ==>
    (L.Mem (SetLib_truthVal L p) (L.univv 0))
Proof
  rpt strip_tac >>
  `!TT. L.Mem TT (L.univv 0) <=> !z. L.Mem z TT ==> z = L.pt`
    by fs[SetLib_def] >>
  simp[SetLib_mem_truthVal]
QED

(* Lean: Fragment.SetLib.eq_pt_of_mem_univ_zero  Lib.lean:161 *)
Theorem SetLib_eq_pt_of_mem_univ_zero:
  !(L : 'V lib) TT x. SetLib L ==>
    (L.Mem TT (L.univv 0) ==> L.Mem x TT ==> x = L.pt)
Proof
  rw[SetLib_def] >> fs[]
QED

(* Lean: Fragment.SetLib.eq_one_of_mem_univ_zero  Lib.lean:164 *)
Theorem SetLib_eq_one_of_mem_univ_zero:
  !(L : 'V lib) TT x. SetLib L ==>
    (L.Mem TT (L.univv 0) ==> L.Mem x TT ==> TT = L.one)
Proof
  rpt strip_tac >>
  `x = L.pt` by metis_tac[SetLib_eq_pt_of_mem_univ_zero] >>
  `!u v. (!z. L.Mem z u <=> L.Mem z v) ==> u = v`
    by fs[SetLib_def] >>
  first_x_assum irule >>
  `!z. L.Mem z L.one <=> z = L.pt` by fs[SetLib_def] >>
  simp[] >> metis_tac[SetLib_eq_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.SetLib.one_mem_univ_zero  Lib.lean:169 *)
Theorem SetLib_one_mem_univ_zero:
  !(L : 'V lib). SetLib L ==>
    (L.Mem L.one (L.univv 0))
Proof
  rw[SetLib_def] >> fs[]
QED

(* Lean: Fragment.SetLib.truthVal_congr  Lib.lean:172 *)
Theorem SetLib_truthVal_congr:
  !(L : 'V lib) p q. SetLib L ==>
    ((p <=> q) ==> SetLib_truthVal L p = SetLib_truthVal L q)
Proof
  simp[]
QED

(* Lean: Fragment.SetLib.lamR_true  Lib.lean:210 *)
Theorem SetLib_lamR_true:
  !(L : 'V lib) A FF. SetLib L ==>
    (SetLib_lamR L T A FF = L.pt)
Proof
  simp[SetLib_lamR_def]
QED

(* Lean: Fragment.SetLib.piR_congr  Lib.lean:213 *)
Theorem SetLib_piR_congr:
  !(L : 'V lib) p A B B'. SetLib L ==>
    ((!x. L.Mem x A ==> B x = B' x) ==>
      SetLib_piR L p A B = SetLib_piR L p A B')
Proof
  rpt gen_tac >> Cases_on `p` >> simp[SetLib_piR_def, SetLib_piProp_def] >>
  rpt strip_tac >> fs[SetLib_def] >> first_x_assum irule >> simp[]
QED

(* Lean: Fragment.SetLib.lamR_congr  Lib.lean:220 *)
Theorem SetLib_lamR_congr:
  !(L : 'V lib) p A FF FF'. SetLib L ==>
    ((!x. L.Mem x A ==> FF x = FF' x) ==>
      SetLib_lamR L p A FF = SetLib_lamR L p A FF')
Proof
  rpt gen_tac >> Cases_on `p` >> rw[SetLib_lamR_def, SetLib_def]
QED

(* Lean: Fragment.SetLib.eq_pt_of_mem_piR_true  Lib.lean:236 *)
Theorem SetLib_eq_pt_of_mem_piR_true:
  !(L : 'V lib) A f B. SetLib L ==>
    (L.Mem f (SetLib_piR L T A B) ==> f = L.pt)
Proof
  simp[SetLib_piR_def, SetLib_piProp_def, SetLib_mem_truthVal]
QED

(* Lean: Fragment.SetLib.app_mem_piR  Lib.lean:241 *)
Theorem SetLib_app_mem_piR:
  !(L : 'V lib) p A f a B. SetLib L ==>
    (L.Mem f (SetLib_piR L p A B) ==> L.Mem a A ==> L.Mem (L.app f a) (B a))
Proof
  rpt gen_tac >> Cases_on `p` >>
  simp[SetLib_piR_def, SetLib_piProp_def] >>
  disch_tac >> simp[SetLib_mem_truthVal] >> rpt strip_tac >>
  fs[SetLib_def] >> metis_tac[]
QED
