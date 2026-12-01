Theory CL3_Semantics_Tower_TowerKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_TowerKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.teleOfFields  Semantics_Tower_TowerKit.lean:86 *)
Definition CL_Semantics_teleOfFields_def:
  (CL_Semantics_teleOfFields : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V CL_SetTheory_Tower_TeleS)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    [] =
    CL_SetTheory_Tower_TeleS_nil /\
  (CL_Semantics_teleOfFields : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V CL_SetTheory_Tower_TeleS)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_SetTheory_Tower_TeleS_cons (CL_Semantics_interp L rho FF)
      (\(a:'V). CL_Semantics_teleOfFields L (CL_Semantics_cons a rho) Fs)
End

(* Lean: ConLeche.Semantics.teleOfFields_nil  Semantics_Tower_TowerKit.lean:95 *)
Theorem CL_Semantics_teleOfFields_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(rho:num -> 'V). CL_Semantics_teleOfFields L rho [] = CL_SetTheory_Tower_TeleS_nil)
Proof
  simp [CL_Semantics_teleOfFields_def]
QED

(* Lean: ConLeche.Semantics.teleOfFields_cons  Semantics_Tower_TowerKit.lean:98 *)
Theorem CL_Semantics_teleOfFields_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (FF:CL_Term_Term) (Fs:CL_Term_Term list).
       CL_Semantics_teleOfFields L rho (FF :: Fs) =
         CL_SetTheory_Tower_TeleS_cons (CL_Semantics_interp L rho FF)
           (\(a:'V). CL_Semantics_teleOfFields L (CL_Semantics_cons a rho) Fs))
Proof
  simp [CL_Semantics_teleOfFields_def]
QED
