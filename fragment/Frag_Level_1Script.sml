Theory Frag_Level_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude

(* Lean: Fragment.Level.eval_zero  Level.lean:58 *)
Theorem Level_eval_zero:
  !phi. Level_eval phi Level_zero = 0
Proof
  simp[Level_eval_def]
QED

(* Lean: Fragment.Level.eval_imax  Level.lean:63 *)
Theorem Level_eval_imax:
  !phi a b. Level_eval phi (Level_imax a b) =
    Level_imaxNat (Level_eval phi a) (Level_eval phi b)
Proof
  simp[Level_eval_def]
QED

(* Lean: Fragment.Level.imaxNat_eq_zero_iff  Level.lean:67 *)
Theorem Level_imaxNat_eq_zero_iff:
  !a b. Level_imaxNat a b = 0 <=> b = 0
Proof
  rw[Level_imaxNat_def, MAX_DEF] >> decide_tac
QED

(* Lean: Fragment.Level.imaxNat_of_ne_zero  Level.lean:73 *)
Theorem Level_imaxNat_of_ne_zero:
  !a b. b <> 0 ==> Level_imaxNat a b = MAX a b
Proof
  simp[Level_imaxNat_def]
QED

(* Lean: Fragment.Level.substVal  Level.lean:97 *)
Definition Level_substVal_def:
  Level_substVal phi ps ls = (\n. Level_eval phi (Level_lookupLevel ps ls n))
End

(* Lean: Fragment.Level.eval_subst  Level.lean:102 *)
Theorem Level_eval_subst:
  !phi ps ls l. Level_eval phi (Level_subst ps ls l) =
    Level_eval (Level_substVal phi ps ls) l
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp[Level_subst_def, Level_eval_def, Level_substVal_def]
QED

Theorem Level_lookupLevel_self:
  !ps n. Level_lookupLevel ps (MAP Level_param ps) n = Level_param n
Proof
  Induct >> simp[Level_lookupLevel_def, ZIP_def, ALOOKUP_def] >> rw[] >> fs[Level_lookupLevel_def]
QED

(* Lean: Fragment.Level.substVal_self  Level.lean:114 *)
Theorem Level_substVal_self:
  !phi ps. Level_substVal phi ps (MAP Level_param ps) = phi
Proof
  simp[FUN_EQ_THM, Level_substVal_def, Level_lookupLevel_self, Level_eval_def]
QED

(* Lean: Fragment.Level.eqList_iff  Level.lean:156 *)
Theorem Level_eqList_iff:
  !lo aa bs. LevelOracle lo ==>
    (Level_eqList lo aa bs <=>
     !phi. MAP (Level_eval phi) aa = MAP (Level_eval phi) bs)
Proof
  gen_tac >>
  `LevelOracle lo ==> !aa bs. Level_eqList lo aa bs <=>
     !phi. MAP (Level_eval phi) aa = MAP (Level_eval phi) bs` suffices_by
    metis_tac[] >>
  simp[LevelOracle_def] >> strip_tac >>
  Induct >> Cases_on `bs` >> simp[Level_eqList_def, FORALL_AND_THM]
QED
