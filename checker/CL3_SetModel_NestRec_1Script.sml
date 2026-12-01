Theory CL3_SetModel_NestRec_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pair CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_SetModel_UnionRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.SClause  SetModel_NestRec.lean:92 *)
Datatype:
  CL_SetTheory_SClause = <|
    w : num ;
    N : num ;
    Is : num -> 'V ;
    Phi : 'FF -> (num -> 'V) -> num -> 'V ;
    Fits : 'FF -> (num -> 'V) -> 'V -> num -> num -> 'V list -> bool ;
    inj : num -> num -> 'V list -> 'V
  |>
End
