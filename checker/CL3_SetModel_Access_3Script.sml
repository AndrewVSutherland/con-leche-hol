Theory CL3_SetModel_Access_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_SetModel_Iter_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_Access_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.AccIter.emptyTup  SetModel_Access.lean:104 *)
Definition CL_SetTheory_AccIter_emptyTup_def:
  (CL_SetTheory_AccIter_emptyTup : 'V CL_SetTheory_ops -> (num -> 'V) -> num -> 'V) (L:'V CL_SetTheory_ops)
    (Is:num -> 'V)
    (m:num) =
    CL_SetTheory_famOf L (\(x:'V). CL_SetTheory_empty L) (Is m)
End

(* Lean: ConLeche.SetTheory.AccIter.unionTup  SetModel_Access.lean:107 *)
Definition CL_SetTheory_AccIter_unionTup_def:
  (CL_SetTheory_AccIter_unionTup : 'V CL_SetTheory_ops -> (num -> 'V) -> 'V -> ('V -> num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (Is:num -> 'V)
    (A:'V)
    (FF:'V -> num -> 'V)
    (m:num) =
    CL_SetTheory_famOf L (\(i:'V). L.sUnion (L.image (\(a:'V). CL_SetTheory_app L (FF a m) i) A)) (Is m)
End
