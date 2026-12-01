Theory Frag_IndCommon_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_IndCommon_1
  Frag_IndCommon_2

Theorem mem_recFields_filterMap:
  !xs f b. MEM b (List_filterMap f xs) ==>
    ?a. MEM a xs /\ f a = SOME b
Proof
  Induct_on `xs` >> simp[List_filterMap_def] >>
  rpt gen_tac >> Cases_on `f h` >> fs[] >> metis_tac[]
QED

(* Lean: Fragment.mem_recFields  IndCommon.lean:362 *)
Theorem mem_recFields:
  !c kf. MEM kf (CtorSpec_recFields c) ==>
    oEL (LENGTH c.fields - 1 - FST kf) c.fields = SOME (SND kf) /\
    FST kf < LENGTH c.fields /\ Field_isRec (SND kf)
Proof
  simp[CtorSpec_recFields_def] >> rpt gen_tac >>
  disch_then (mp_tac o MATCH_MP mem_recFields_filterMap) >>
  simp[MEM_COUNT_LIST] >>
  disch_then (qx_choose_then `k` strip_assume_tac) >>
  Cases_on `oEL (LENGTH c.fields - 1 - k) c.fields` >>
  gvs[AllCaseEqs()]
QED

(* Aux: First successful list lookup, absent from the shared prelude. *)
Definition List_findSomeQ_def:
  List_findSomeQ f [] = NONE /\
  List_findSomeQ f (a :: as) =
    case f a of SOME b => SOME b | NONE => List_findSomeQ f as
End

(* Lean: Fragment.IndSpec.ctorOf?  IndCommon.lean:379 *)
Definition IndSpec_ctorOfQ_def:
  IndSpec_ctorOfQ (SS : IndSpec) n =
    List_findSomeQ (\j. case oEL j SS.toIndBase.ctors of
                         SOME c => if c.name = n then SOME (j, c) else NONE
                       | NONE => NONE) (COUNT_LIST (IndSpec_n SS))
End
