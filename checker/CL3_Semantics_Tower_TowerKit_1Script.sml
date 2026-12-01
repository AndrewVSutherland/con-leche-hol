Theory CL3_Semantics_Tower_TowerKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Semantics_Interp
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.consList  Semantics_Tower_TowerKit.lean:70 *)
Definition CL_Semantics_consList_def:
  (CL_Semantics_consList : 'V list -> (num -> 'V) -> num -> 'V) [] (rho:num -> 'V) = rho /\
  (CL_Semantics_consList : 'V list -> (num -> 'V) -> num -> 'V) ((a:'V) :: (ass:'V list)) (rho:num -> 'V) =
    CL_Semantics_consList ass (CL_Semantics_cons a rho)
End

(* Lean: ConLeche.Semantics.consList_nil  Semantics_Tower_TowerKit.lean:80 *)
Theorem CL_Semantics_consList_nil:
  !(rho:num -> 'V). CL_Semantics_consList [] rho = rho
Proof
  simp [CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.consList_cons  Semantics_Tower_TowerKit.lean:83 *)
Theorem CL_Semantics_consList_cons:
  !(a:'V) (ass:'V list) (rho:num -> 'V).
    CL_Semantics_consList (a :: ass) rho = CL_Semantics_consList ass (CL_Semantics_cons a rho)
Proof
  simp [CL_Semantics_consList_def]
QED
