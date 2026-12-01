Theory CLT_Term_Const
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.lv  ConLeche/Term/Const.lean:20-21 *)
Definition CL_Term_lv_def:
  CL_Term_lv us i = CL_List_getD us i 0
End

(* Lean: ConLeche.Term.levMax  ConLeche/Term/Const.lean:39-42 *)
Definition CL_Term_levMax_def:
  CL_Term_levMax us = FOLDR (\x x1. MAX x x1) 0 us
End

(* Lean: ConLeche.Term.tupleIdxSort  ConLeche/Term/Const.lean:53-54 *)
Definition CL_Term_tupleIdxSort_def:
  CL_Term_tupleIdxSort us = CL_Term_levMax us + 1
End

(* Lean: ConLeche.Term.tupleFamSort  ConLeche/Term/Const.lean:56-58 *)
Definition CL_Term_tupleFamSort_def:
  CL_Term_tupleFamSort k us = MAX (CL_Term_levMax us) (CL_Term_lv us k + 1)
End
