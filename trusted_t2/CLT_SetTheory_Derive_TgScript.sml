Theory CLT_SetTheory_Derive_Tg
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.tg  ConLeche/SetTheory/Derive/Tg.lean:39-43 *)
Definition CL_SetTheory_tg_def:
  CL_SetTheory_tg L 0 = CL_SetTheory_univZero L /\
  CL_SetTheory_tg L (SUC n) = L.univChain (n + 2)
End
