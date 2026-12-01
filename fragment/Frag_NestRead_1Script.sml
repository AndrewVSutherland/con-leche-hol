Theory Frag_NestRead_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3
  Frag_InstallScope_4 Frag_InstallScope_5

Libs intLib

(* Lean: Fragment.Expr.inst_not_uses  NestRead.lean:40 *)
Theorem Expr_inst_not_uses:
  !e a k. ~Expr_usesVar k e ==> !c. MEM c (Expr_consts (Expr_inst e a k)) ==> MEM c (Expr_consts e)
Proof
  Induct_on `e` >> rw[Expr_inst_def, Expr_usesVar_def, Expr_consts_def, MEM_APPEND] >>
  fs[Expr_consts_def, MEM_APPEND] >> metis_tac[]
QED

(* Lean: Fragment.Expr.usesVar_liftN_gap  NestRead.lean:81 *)
Theorem Expr_usesVar_liftN_gap:
  !a n k i. k <= i ==> i < k + n ==> ~Expr_usesVar i (Expr_liftN n a k)
Proof
  Induct_on `a` >> rw[Expr_usesVar_def, Expr_liftN_def] >>
  TRY (rw[Expr_usesVar_def] >> intLib.ARITH_TAC) >>
  `k + 1 <= i + 1 /\ i + 1 < k + 1 + n` by intLib.ARITH_TAC >>
  metis_tac[]
QED

(* Lean: Fragment.Expr.usesVar_inst_lt  NestRead.lean:99 *)
Theorem Expr_usesVar_inst_lt:
  !e a i k. i < k ==> Expr_usesVar i (Expr_inst e a k) = Expr_usesVar i e
Proof
  Induct_on `e` >-
    (rw[Expr_inst_def, Expr_usesVar_def] >>
     TRY intLib.ARITH_TAC >>
     `~Expr_usesVar i (Expr_liftN k a 0)` by
       (irule Expr_usesVar_liftN_gap >> simp[]) >>
     fs[] >> intLib.ARITH_TAC) >>
  rw[Expr_inst_def, Expr_usesVar_def] >>
  `i + 1 < k + 1` by intLib.ARITH_TAC >> fs[]
QED

(* Lean: Fragment.Expr.closedAt_inst  NestRead.lean:131 *)
Theorem Expr_closedAt_inst:
  !e a k j. k <= j ==> Expr_closedAt (j + 1) e ==> Expr_closedAt (j - k) a ==> Expr_closedAt j (Expr_inst e a k)
Proof
  Induct_on `e` >-
    (rw[Expr_inst_def, Expr_closedAt_def] >>
     TRY intLib.ARITH_TAC >>
     mp_tac (Q.SPECL [`k`,`a`,`0`,`j - k`] Expr_closedAt_liftN) >>
     `j - k + k = j` by intLib.ARITH_TAC >> simp[]) >>
  rw[Expr_inst_def, Expr_closedAt_def] >> fs[] >>
  first_x_assum irule >> simp[] >>
  `k + 1 <= j + 1 /\ j + 1 - (k + 1) = j - k` by intLib.ARITH_TAC >>
  fs[]
QED

(* Lean: Fragment.Expr.lparamsIn_inst  NestRead.lean:169 *)
Theorem Expr_lparamsIn_inst:
  !ps e a k. Expr_lparamsIn ps e ==> Expr_lparamsIn ps a ==> Expr_lparamsIn ps (Expr_inst e a k)
Proof
  gen_tac >> Induct_on `e` >>
  rw[Expr_inst_def, Expr_lparamsIn_def, Expr_lparamsIn_liftN] >> fs[]
QED

(* Lean: Fragment.Expr.usesVar_instL  NestRead.lean:200 *)
Theorem Expr_usesVar_instL:
  !ps ls e i. Expr_usesVar i (Expr_instL ps ls e) = Expr_usesVar i e
Proof
  rpt gen_tac >> qid_spec_tac `i` >> Induct_on `e` >>
  simp[Expr_instL_def, Expr_usesVar_def]
QED

(* Lean: Fragment.Expr.closedAt_instChainAt  NestRead.lean:215 *)
Theorem Expr_closedAt_instChainAt:
  !args e d j. Expr_closedAt (d + LENGTH args + j) e ==>
  (!a. MEM a args ==> Expr_closedAt j a) ==> Expr_closedAt (d + j) (Expr_instChainAt e args d)
Proof
  Induct_on `args` >> simp[Expr_instChainAt_def] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  irule Expr_closedAt_inst >> simp[] >>
  `d + LENGTH args + j + 1 = d + SUC (LENGTH args) + j /\
   d + LENGTH args + j - (d + LENGTH args) = j` by intLib.ARITH_TAC >>
  fs[ADD1]
QED

(* Lean: Fragment.Expr.consts_instChainAt  NestRead.lean:229 *)
Theorem Expr_consts_instChainAt:
  !args e d c. MEM c (Expr_consts (Expr_instChainAt e args d)) ==>
  MEM c (Expr_consts e) \/ (?a. MEM a args /\ MEM c (Expr_consts a))
Proof
  Induct_on `args` >> simp[Expr_instChainAt_def] >>
  metis_tac[Expr_consts_inst]
QED
