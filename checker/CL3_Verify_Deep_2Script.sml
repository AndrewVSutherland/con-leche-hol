Theory CL3_Verify_Deep_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Prelude CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Shift_1 CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_EnvWF_1
  CLT_Verify_EnvWF CLT3_Kernel_Error CLT3_Kernel_Env CLT_Verify_Shift CLT3_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CL_Verify_InferLemmas_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_CoreDefs_1
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Deep_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.isLit_shiftFrom  Verify_Deep.lean:194 *)
Theorem CL_isLit_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isLit (CL_Expr_shiftFrom p e) <=> CL_Expr_isLit e
Proof
  gen_tac >> Cases >> simp [CL_Expr_shiftFrom_def, CL_Expr_isLit_def] >>
  IF_CASES_TAC >> simp [CL_Expr_isLit_def]
QED

(* Lean: ConLeche.shiftFrom_natLitToConstructor  Verify_Deep.lean:198 *)
Theorem CL_shiftFrom_natLitToConstructor:
  !(p:num) (n:num). CL_Expr_shiftFrom p (CL_natLitToConstructor n) = CL_natLitToConstructor n
Proof
  gen_tac >> Cases >> simp [CL_natLitToConstructor_def, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.litToCtorIfNat_shiftFrom  Verify_Deep.lean:203 *)
Theorem CL_litToCtorIfNat_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr).
    CL_litToCtorIfNat env (CL_Expr_shiftFrom p e) = CL_Expr_shiftFrom p (CL_litToCtorIfNat env e)
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_shiftFrom_def, CL_litToCtorIfNat_def] >>
  TRY (IF_CASES_TAC >> simp [CL_litToCtorIfNat_def] >> NO_TAC) >>
  rename1 `CL_Expr_lit ll` >> Cases_on `ll` >> simp [CL_litToCtorIfNat_def] >>
  rw [CL_shiftFrom_natLitToConstructor, CL_Expr_shiftFrom_def, CL_litToCtorIfNat_def]
QED

(* Lean: ConLeche.unfoldDefinition_shiftFrom  Verify_Deep.lean:218 *)
Theorem CL_unfoldDefinition_shiftFrom:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:num) (e:CL_Expr).
       CL_unfoldDefinition env (CL_Expr_shiftFrom p e) =
         OPTION_MAP (CL_Expr_shiftFrom p) (CL_unfoldDefinition env e))
Proof
  rpt strip_tac >> simp [CL_unfoldDefinition_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp [] >> NO_TAC) >>
  rename1 `CL_Env_findQ env nn` >> Cases_on `CL_Env_findQ env nn` >> simp [] >> Cases_on `x` >> simp [] >>
  IF_CASES_TAC >> simp [CL_Expr_getAppArgs_shiftFrom, CL_Expr_shiftFrom_mkAppN] >>
  AP_THM_TAC >> AP_TERM_TAC >> CONV_TAC SYM_CONV >>
  irule CL_Expr_shiftFrom_eq_self_of_not_hasFvar >>
  simp [CL_Expr_hasFvar_instantiateLevelParams] >>
  imp_res_tac CL_Env_findQ_mem >> fs [CL_EnvWF_def] >>
  qpat_x_assum `!c. MEM c _ ==> CL_ConstWF _ c` (drule_then mp_tac) >>
  simp [CL_ConstWF_def]
QED

(* Lean: ConLeche.headHint_shiftFrom  Verify_Deep.lean:253 *)
Theorem CL_headHint_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr). CL_headHint env (CL_Expr_shiftFrom p e) = CL_headHint env e
Proof
  rpt gen_tac >> simp [CL_headHint_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.unfoldableHead_shiftFrom  Verify_Deep.lean:263 *)
Theorem CL_unfoldableHead_shiftFrom:
  !(env:CL_Env) (p:num) (e:CL_Expr).
    CL_unfoldableHead env (CL_Expr_shiftFrom p e) <=> CL_unfoldableHead env e
Proof
  rpt gen_tac >> simp [CL_unfoldableHead_def, CL_Expr_getAppFn_shiftFrom] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.sameConstHeads_shiftFrom  Verify_Deep.lean:273 *)
Theorem CL_sameConstHeads_shiftFrom:
  !(p:num) (a:CL_Expr) (b:CL_Expr).
    CL_sameConstHeads (CL_Expr_shiftFrom p a) (CL_Expr_shiftFrom p b) <=> CL_sameConstHeads a b
Proof
  rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
  simp [CL_Expr_shiftFrom_def, CL_sameConstHeads_def, CL_Expr_getAppFn_shiftFrom] >>
  rpt (COND_CASES_TAC >> simp [CL_sameConstHeads_def]) >>
  rpt ((fn (asl,w) =>
    let val h = find_term (can (match_term ``CL_Expr_getAppFn e``)) w
    in STRUCT_CASES_TAC (ISPEC h CL_Expr_nchotomy) (asl,w) end) >>
    simp [CL_Expr_shiftFrom_def] >> rpt (COND_CASES_TAC >> simp []))
QED

(* Lean: ConLeche.piResidual_shiftFrom  Verify_Deep.lean:291 *)
Theorem CL_piResidual_shiftFrom:
  !(p:num) (ass:CL_Expr list) (t:CL_Expr).
    CL_piResidual (CL_Expr_shiftFrom p t) (MAP (CL_Expr_shiftFrom p) ass) =
      OPTION_MAP (CL_Expr_shiftFrom p) (CL_piResidual t ass)
Proof
  gen_tac >> Induct >> simp [CL_piResidual_def] >>
  gen_tac >> Cases_on `t` >>
  simp [CL_Expr_shiftFrom_def, CL_piResidual_def, GSYM CL_Expr_shiftFrom_instantiate1_gen] >>
  IF_CASES_TAC >> simp [CL_piResidual_def]
QED

(* Lean: ConLeche.WhnfCoreShift  Verify_Deep.lean:308 *)
Definition CL_WhnfCoreShift_def:
  (CL_WhnfCoreShift : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(c:bool) (p:num) (d:num).
      p <= d ==>
      (!(e:CL_Expr).
         CL_Expr_WScoped d e ==>
         CL_whnfCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) c =
           CL_Except_map (CL_Expr_shiftFrom p) (CL_whnfCore mode eager env fuel d e c))
End

(* Lean: ConLeche.WhnfShift  Verify_Deep.lean:314 *)
Definition CL_WhnfShift_def:
  (CL_WhnfShift : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(p:num) (d:num).
      p <= d ==>
      (!(e:CL_Expr).
         CL_Expr_WScoped d e ==>
         CL_whnf mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) =
           CL_Except_map (CL_Expr_shiftFrom p) (CL_whnf mode eager env fuel d e))
End

(* Lean: ConLeche.InferShift  Verify_Deep.lean:320 *)
Definition CL_InferShift_def:
  (CL_InferShift : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(p:num) (d:num).
      p <= d ==>
      (!(e:CL_Expr).
         CL_Expr_WScoped d e ==>
         CL_inferTypeCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) =
           CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeCore mode eager env fuel d e))
End

(* Lean: ConLeche.DefEqShift  Verify_Deep.lean:326 *)
Definition CL_DefEqShift_def:
  (CL_DefEqShift : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(p:num) (d:num).
      p <= d ==>
      (!(a:CL_Expr) (b:CL_Expr).
         CL_Expr_WScoped d a ==>
         CL_Expr_WScoped d b ==>
         CL_isDefEqCore mode eager env fuel (d + 1) (CL_Expr_shiftFrom p a) (CL_Expr_shiftFrom p b) =
           CL_isDefEqCore mode eager env fuel d a b)
End

(* Lean: ConLeche.InferIOShift  Verify_Deep.lean:332 *)
Definition CL_InferIOShift_def:
  (CL_InferIOShift : CL_CheckMode -> bool -> CL_Env -> num -> bool) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env)
    (fuel:num) <=>
    !(p:num) (d:num).
      p <= d ==>
      (!(e:CL_Expr).
         CL_Expr_WScoped d e ==>
         CL_inferTypeIO mode eager env fuel (d + 1) (CL_Expr_shiftFrom p e) =
           CL_Except_map (CL_Expr_shiftFrom p) (CL_inferTypeIO mode eager env fuel d e))
End

(* Lean: ConLeche.ShiftClaims  Verify_Deep.lean:339 *)
Definition CL_ShiftClaims_def:
  CL_ShiftClaims (mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) <=>
    CL_WhnfCoreShift mode eager env fuel /\
    CL_WhnfShift mode eager env fuel /\
    CL_InferShift mode eager env fuel /\
    CL_DefEqShift mode eager env fuel /\
    CL_DefEqShift mode T env fuel /\
    CL_InferIOShift mode eager env fuel
End

(* Lean: ConLeche.isEagerReduce_shiftFrom  Verify_Deep.lean:355 *)
Theorem CL_isEagerReduce_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_isEagerReduce (CL_Expr_shiftFrom p e) <=> CL_Expr_isEagerReduce e
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_shiftFrom_def, CL_Expr_isEagerReduce_def] >>
  TRY (IF_CASES_TAC >> simp [CL_Expr_isEagerReduce_def] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `CL_Expr_shiftFrom p ee1` >> Cases_on `ee1` >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_isEagerReduce_def] >>
  TRY (IF_CASES_TAC >> simp [CL_Expr_isEagerReduce_def] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `CL_Expr_shiftFrom p ee2` >> Cases_on `ee2` >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_isEagerReduce_def] >>
  IF_CASES_TAC >> simp [CL_Expr_isEagerReduce_def]
QED

Theorem deep_pure_whnf_shift[local]:
  CL_ShiftClaims mode eager env fuel /\ p <= d /\ CL_Expr_WScoped d e ==>
  (CL_pureFns mode eager env fuel).whnf (d + 1) (CL_Expr_shiftFrom p e) =
    CL_Except_map (CL_Expr_shiftFrom p) ((CL_pureFns mode eager env fuel).whnf d e)
Proof
  simp [CL_ShiftClaims_def, CL_WhnfShift_def, CL_whnf_def] >> metis_tac []
QED

(* Lean: ConLeche.ensureSort_shift  Verify_Deep.lean:376 *)
Theorem CL_ensureSort_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_ensureSort_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e) =
            CL_ensureSort_CheckM (CL_pureFns mode eager env fuel) env d e))
Proof
  rpt strip_tac >> simp [CL_ensureSort_CheckM_def] >>
  drule_all deep_pure_whnf_shift >> disch_then (fn th => REWRITE_TAC [th]) >>
  Cases_on `(CL_pureFns mode eager env fuel).whnf d e` >>
  simp [CL_Except_map_def, CL_Except_bind_def] >>
  rename1 `CL_Expr_shiftFrom p w` >> Cases_on `w` >>
  simp [CL_Expr_shiftFrom_def] >> IF_CASES_TAC >> simp []
QED

Theorem deep_map_ok[local]:
  CL_Except_map f (CL_Except_ok v) = CL_Except_ok (f v)
Proof
  simp [CL_Except_map_def]
QED

Theorem deep_bind_map[local]:
  (!z. g (f z) = CL_Except_map h (k z)) ==>
  CL_Except_bind (CL_Except_map f x) g = CL_Except_map h (CL_Except_bind x k)
Proof
  Cases_on `x` >> simp [CL_Except_map_def, CL_Except_bind_def]
QED

Theorem deep_natOpResult_shift[local]:
  OPTION_MAP (CL_Expr_shiftFrom p) (CL_natOpResult c n m) = CL_natOpResult c n m
Proof
  Cases_on `CL_natOpResult c n m` >> simp [] >>
  drule CL_natOpResult_shape >> strip_tac >> simp [CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.reduceNat_shift  Verify_Deep.lean:387 *)
Theorem CL_reduceNat_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e) =
            CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
              (CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env d e)))
Proof
  rpt strip_tac >> Cases_on `e` >>
  simp [CL_Expr_shiftFrom_def, CL_reduceNat_CheckM_def, deep_map_ok] >>
  TRY (IF_CASES_TAC >> simp [CL_reduceNat_CheckM_def, deep_map_ok] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `CL_Expr_app (CL_Expr_shiftFrom p ee1) _` >> Cases_on `ee1` >>
  fs [CL_Expr_shiftFrom_def, CL_reduceNat_CheckM_def, deep_map_ok, CL_Expr_WScoped_def] >>
  TRY (IF_CASES_TAC >> simp [CL_reduceNat_CheckM_def, deep_map_ok] >> NO_TAC) >>
  TRY (qmatch_goalsub_abbrev_tac `CL_Expr_app (CL_Expr_app (CL_Expr_shiftFrom p ee2) _) _` >>
       Cases_on `ee2` >>
       fs [CL_Expr_shiftFrom_def, CL_reduceNat_CheckM_def, deep_map_ok, CL_Expr_WScoped_def]) >>
  TRY (IF_CASES_TAC >> simp [CL_reduceNat_CheckM_def, deep_map_ok] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `CL_Expr_const _ ll` >> Cases_on `ll` >>
  simp [CL_reduceNat_CheckM_def, deep_map_ok] >>
  IF_CASES_TAC >> simp [deep_map_ok] >>
  asm_simp_tac (srw_ss()) [deep_pure_whnf_shift] >>
  rpt (irule deep_bind_map >> gen_tac >> simp [CL_rawNatLitQ_shiftFrom] >>
       BasicProvers.TOP_CASE_TAC >> simp [deep_map_ok, CL_Expr_shiftFrom_def, deep_natOpResult_shift] >>
       asm_simp_tac (srw_ss()) [deep_pure_whnf_shift])
QED

(* Lean: ConLeche.reduceNatIf_shift  Verify_Deep.lean:455 *)
Theorem CL_reduceNatIf_shift:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==>
    CL_ShiftClaims mode eager env fuel ==>
    (!(p:num) (d:num).
       p <= d ==>
       (!(e:CL_Expr).
          CL_Expr_WScoped d e ==>
          (!(g:bool).
             (if g then
                CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env (d + 1) (CL_Expr_shiftFrom p e)
              else
                CL_Except_ok NONE) =
               CL_Except_map (\x. OPTION_MAP (CL_Expr_shiftFrom p) x)
                 (if g then
                    CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env d e
                  else
                    CL_Except_ok NONE))))
Proof
  rpt strip_tac >> Cases_on `g` >> simp [deep_map_ok] >>
  metis_tac [CL_reduceNat_shift]
QED

(* Lean: ConLeche.reduceNatIf_some  Verify_Deep.lean:469 *)
Theorem CL_reduceNatIf_some:
  !(g:bool) (x:(CL_CheckError, CL_Expr option) CL_Except) (a:CL_Expr).
    (if g then x else CL_Except_ok NONE) = CL_Except_ok (SOME a) ==> x = CL_Except_ok (SOME a)
Proof
  Cases >> simp []
QED
