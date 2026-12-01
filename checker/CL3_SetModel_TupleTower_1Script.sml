Theory CL3_SetModel_TupleTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetModel_TupleTower CLT_SetTheory_Core
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Univ
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.TeleS  SetModel_TupleTower.lean:66 *)
(* defined in the shared theory CL_T3TeleS (harness/t3/lemmas): the type 'V CL_SetTheory_Tower_TeleS with constructors
   CL_SetTheory_Tower_TeleS_nil, CL_SetTheory_Tower_TeleS_cons A B; the length index is the predicate CL_TeleS_ok n T *)

(* Lean: ConLeche.SetTheory.Tower.FitsS  SetModel_TupleTower.lean:74 *)
Definition CL_SetTheory_Tower_FitsS_def:
  ((CL_SetTheory_Tower_FitsS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     0
     CL_SetTheory_Tower_TeleS_nil
     [] <=>
     T) /\
  ((CL_SetTheory_Tower_FitsS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     0
     CL_SetTheory_Tower_TeleS_nil
     (_ :: _) <=>
     F) /\
  ((CL_SetTheory_Tower_FitsS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     (SUC _)
     (CL_SetTheory_Tower_TeleS_cons _ _)
     [] <=>
     F) /\
  ((CL_SetTheory_Tower_FitsS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     (SUC (n:num))
     (CL_SetTheory_Tower_TeleS_cons A B)
     ((a:'V) :: (ass:'V list)) <=>
     L.Mem a A /\ CL_SetTheory_Tower_FitsS L n (B a) ass)
End

(* Lean: ConLeche.SetTheory.Tower.towerSet  SetModel_TupleTower.lean:82 *)
Definition CL_SetTheory_Tower_towerSet_def:
  (CL_SetTheory_Tower_towerSet : 'V CL_SetTheory_ops -> num -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    0
    CL_SetTheory_Tower_TeleS_nil =
    CL_SetTheory_unitSetAt L w /\
  (CL_SetTheory_Tower_towerSet : 'V CL_SetTheory_ops -> num -> num -> 'V CL_SetTheory_Tower_TeleS -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (SUC (n:num))
    (CL_SetTheory_Tower_TeleS_cons A B) =
    CL_SetTheory_sigmaSet L w A (\(a:'V). CL_SetTheory_Tower_towerSet L w n (B a))
End
