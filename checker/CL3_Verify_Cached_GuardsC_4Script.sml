Theory CL3_Verify_Cached_GuardsC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_ExprOpsC CL_Kernel_Expr_2 CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Shift
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT3_Cached_StateC CL_Kernel_Name_1 CLT_Kernel_Env
  CLT3_Kernel_FEnv CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_CoreDefs_1
  CL3_Verify_EnvBound_1 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.LeafBase  Verify_Cached_GuardsC.lean:607 *)
Definition CL_Expr_LeafBase_def:
  (CL_Expr_LeafBase : (num # CL_Expr) list -> (num # CL_Expr) list -> bool) (bl:(num # CL_Expr) list)
    (B':(num # CL_Expr) list) <=>
    !(l:num # CL_Expr). MEM l (CL_Expr_leavesEr bl) <=> MEM l B'
End

(* Lean: ConLeche.Expr.leafMem_iff  Verify_Cached_GuardsC.lean:613 *)
Theorem CL_Expr_leafMem_iff:
  !(bl:(num # CL_Expr) list) (idx:num) (ty:CL_Expr).
    CL_Expr_leafMem bl idx ty <=> MEM (idx, ty) (CL_Expr_leavesEr bl)
Proof
  Induct >- simp [CL_Expr_leafMem_def, CL_Expr_leavesEr_def] >>
  Cases_on `h` >>
  simp [CL_Expr_leafMem_def, CL_Expr_leavesEr_cons] >> metis_tac []
QED

(* Lean: ConLeche.Expr.leafMem_spec  Verify_Cached_GuardsC.lean:632 *)
Theorem CL_Expr_leafMem_spec:
  !(bl:(num # CL_Expr) list) (B':(num # CL_Expr) list).
    CL_Expr_LeafBase bl B' ==> (!(idx:num) (ty:CL_Expr). CL_Expr_leafMem bl idx ty <=> MEM (idx, ty) B')
Proof
  simp [CL_Expr_LeafBase_def, CL_Expr_leafMem_iff]
QED

(* Lean: ConLeche.Expr.fvarLeavesC_leafBase  Verify_Cached_GuardsC.lean:640 *)
Theorem CL_Expr_fvarLeavesC_leafBase:
  !(base:CL_Expr). CL_Expr_LeafBase (CL_Expr_fvarLeavesC base) (CL_Expr_fvarLeaves base)
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`base`, `\y:CL_Expr. F`, `[]`, `FEMPTY`]
    CL_Expr_fvarLeavesGoC_spec) >>
  simp [CL_Expr_SeenInv_empty, CL_Expr_leavesEr_def, CL_Expr_LeafBase_def,
        CL_Expr_fvarLeavesC_def]
QED

(* Lean: ConLeche.Expr.leavesSubP_cut_spec  Verify_Cached_GuardsC.lean:653 *)
Theorem CL_Expr_leavesSubP_cut_spec:
  !(B':(num # CL_Expr) list) (e:CL_Expr).
    CL_Expr_fvarB e = 0 ==> (T <=> EVERY (\(l:num # CL_Expr). MEM l B') (CL_Expr_fvarLeaves e))
Proof
  rpt strip_tac >>
  `CL_Expr_fvarsBelow 0 e` by
    (irule CL_Expr_fvarB_le >> simp []) >>
  simp [CL_Expr_fvarLeaves_nil_of_fvarsBelow_zero]
QED

(* Lean: ConLeche.Expr.leavesSubP_spec  Verify_Cached_GuardsC.lean:662 *)
Theorem CL_Expr_leavesSubP_spec:
  !(bl:(num # CL_Expr) list) (B':(num # CL_Expr) list).
    CL_Expr_LeafBase bl B' ==>
    (!(e:CL_Expr). CL_Expr_leavesSubP bl e <=> EVERY (\(l:num # CL_Expr). MEM l B') (CL_Expr_fvarLeaves e))
Proof
  rpt gen_tac >> disch_then (assume_tac o MATCH_MP CL_Expr_leafMem_spec) >>
  Induct >>
  simp [Once CL_Expr_leavesSubP_def, CL_Expr_fvarLeaves_bvar,
        CL_Expr_fvarLeaves_sort, CL_Expr_fvarLeaves_const, CL_Expr_fvarLeaves_lit] >>
  rpt gen_tac >>
  (fn g as (_, w) => ASM_CASES_TAC (fst (boolSyntax.dest_disj (lhs w))) g) >>
  fs [CL_Expr_leavesSubP_cut_spec] >>
  fs [CL_Expr_fvarLeaves_fvar, CL_Expr_fvarLeaves_app, CL_Expr_fvarLeaves_lam,
      CL_Expr_fvarLeaves_forallE, CL_Expr_fvarLeaves_letE, CL_Expr_fvarLeaves_proj,
      EVERY_APPEND, CONJ_ASSOC]
QED

(* Lean: ConLeche.Expr.leavesSubC_spec  Verify_Cached_GuardsC.lean:710 *)
Theorem CL_Expr_leavesSubC_spec:
  !(bl:(num # CL_Expr) list) (B':(num # CL_Expr) list).
    CL_Expr_LeafBase bl B' ==>
    (!(e:CL_Expr). CL_Expr_leavesSubC bl e <=> EVERY (\(l:num # CL_Expr). MEM l B') (CL_Expr_fvarLeaves e))
Proof
  rpt gen_tac >> disch_then (assume_tac o MATCH_MP CL_Expr_leavesSubP_spec) >>
  gen_tac >> Cases_on `CL_Expr_fvarB e = 0` >>
  simp [CL_Expr_leavesSubC_def, CL_Expr_leavesSubP_cut_spec]
QED

(* Lean: ConLeche.Expr.leafGuard_spec  Verify_Cached_GuardsC.lean:720 *)
Theorem CL_Expr_leafGuard_spec:
  !(fab:CL_Expr) (base:CL_Expr).
    CL_Expr_leafGuard fab base <=>
      EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves base)) (CL_Expr_fvarLeaves fab)
Proof
  rpt gen_tac >> Cases_on `CL_Expr_hasFvar fab` >> simp [CL_Expr_leafGuard_def] >-
    metis_tac [CL_Expr_leavesSubC_spec, CL_Expr_fvarLeavesC_leafBase] >>
  `CL_Expr_fvarsBelow 0 fab` by
    fs [CL_Expr_hasFvar_eq_false_iff, CL_Expr_fvarsBelow_iff] >>
  simp [CL_Expr_fvarLeaves_nil_of_fvarsBelow_zero]
QED

(* Lean: ConLeche.Cached.rawNatLitC?_spec  Verify_Cached_GuardsC.lean:753 *)
Theorem CL_Cached_rawNatLitCQ_spec:
  !(e:CL_Expr). CL_Cached_rawNatLitCQ e = CL_rawNatLitQ e
Proof
  Cases >> simp [CL_Cached_rawNatLitCQ_def, CL_rawNatLitQ_def] >>
  ((rename1 `CL_Cached_rawNatLitCQ (CL_Expr_const _ us) = _` >> Cases_on `us`) ORELSE
   (rename1 `CL_Cached_rawNatLitCQ (CL_Expr_lit l) = _` >> Cases_on `l`)) >>
  simp [CL_Cached_rawNatLitCQ_def, CL_rawNatLitQ_def]
QED

(* Lean: ConLeche.Cached.etaCtorShapeC_spec'  Verify_Cached_GuardsC.lean:768 *)
Theorem CL_Cached_etaCtorShapeC_spec':
  !(env:CL_Env) (e:CL_Expr) (ex:CL_Expr).
    e = ex ==> (CL_Cached_etaCtorShapeC (CL_mkFEnv env) e <=> CL_etaCtorShape env ex)
Proof
  simp [CL_Cached_etaCtorShapeC_def, CL_etaCtorShape_def,
        CL_Expr_getAppArgsC_spec, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.headHintC_spec  Verify_Cached_GuardsC.lean:784 *)
Theorem CL_Cached_headHintC_spec:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_headHintC (CL_mkFEnv env) e = CL_headHint env e
Proof
  simp [CL_Cached_headHintC_def, CL_headHint_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.unfoldableHeadC_spec  Verify_Cached_GuardsC.lean:806 *)
Theorem CL_Cached_unfoldableHeadC_spec:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_unfoldableHeadC (CL_mkFEnv env) e <=> CL_unfoldableHead env e
Proof
  simp [CL_Cached_unfoldableHeadC_def, CL_unfoldableHead_def, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.andRescueSlotsF_spec  Verify_Cached_GuardsC.lean:826 *)
Theorem CL_Cached_andRescueSlotsF_spec:
  !(env:CL_Env) (ctor:CL_Name) (nP:num).
    CL_FEnv_andRescueSlotsF (CL_mkFEnv env) ctor nP <=> CL_andRescueSlots env ctor nP
Proof
  rpt gen_tac >>
  `CL_FEnv_findProjQ (CL_mkFEnv env) = CL_Env_findProjQ env` by
    simp [FUN_EQ_THM, CL_mkFEnv_findProjQ] >>
  simp [CL_FEnv_andRescueSlotsF_def, CL_andRescueSlots_def]
QED

(* Lean: ConLeche.Cached.sameConstHeadsC_spec  Verify_Cached_GuardsC.lean:837 *)
Theorem CL_Cached_sameConstHeadsC_spec:
  !(a:CL_Expr) (b:CL_Expr). CL_Cached_sameConstHeadsC a b <=> CL_sameConstHeads a b
Proof
  Cases >> Cases >> simp [CL_Cached_sameConstHeadsC_def, CL_sameConstHeads_def]
QED

(* Lean: ConLeche.Cached.wscopedB_spec'  Verify_Cached_GuardsC.lean:858 *)
Theorem CL_Cached_wscopedB_spec':
  !(d:num) (e:CL_Expr) (ex:CL_Expr). e = ex ==> (CL_Expr_wscopedBC d e <=> CL_Expr_wscopedB d ex)
Proof
  simp [CL_Expr_wscopedBC_spec]
QED
