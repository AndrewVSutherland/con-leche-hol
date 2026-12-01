Theory CLT_Semantics_Tower_TowerKit
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkLamsAV  ConLeche/Semantics/Tower/TowerKit.lean:525-528 *)
Definition CL_Semantics_mkLamsAV_def:
  CL_Semantics_mkLamsAV [] b = b /\
  CL_Semantics_mkLamsAV (d :: ds) b = CL_Term_Term_lam d (CL_Semantics_mkLamsAV ds b)
End

(* Lean: ConLeche.Semantics.mkPisAV  ConLeche/Semantics/Tower/TowerKit.lean:530-534 *)
Definition CL_Semantics_mkPisAV_def:
  CL_Semantics_mkPisAV [] b = b /\
  CL_Semantics_mkPisAV (d :: ds) b = CL_Term_Term_pi d (CL_Semantics_mkPisAV ds b)
End
