Theory CLT_SetModel_TupleTower
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Sigma
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.mkTower  ConLeche/SetModel/TupleTower.lean:89-95 *)
Definition CL_SetTheory_Tower_mkTower_def:
  CL_SetTheory_Tower_mkTower L [] = CL_SetTheory_empty L /\
  CL_SetTheory_Tower_mkTower L (a :: ass) = CL_SetTheory_spair L a (CL_SetTheory_Tower_mkTower L ass)
End

(* Lean: ConLeche.SetTheory.Tower.projS  ConLeche/SetModel/TupleTower.lean:97-101 *)
Definition CL_SetTheory_Tower_projS_def:
  CL_SetTheory_Tower_projS L 0 x = CL_SetTheory_sfst L x /\
  CL_SetTheory_Tower_projS L (SUC i) x = CL_SetTheory_Tower_projS L i (CL_SetTheory_ssnd L x)
End
