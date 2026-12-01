Theory CLT_Verify_Denote_VClosed
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.bvarsBelow  ConLeche/Verify/Denote/VClosed.lean:26-38 *)
Definition CL_Term_Term_bvarsBelow_def:
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_bvar i) <=> i < n) /\
  (CL_Term_Term_bvarsBelow _ (CL_Term_Term_sort _) <=> T) /\
  (CL_Term_Term_bvarsBelow _ (CL_Term_Term_const _ _) <=> T) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_app f a) <=>
     CL_Term_Term_bvarsBelow n f /\ CL_Term_Term_bvarsBelow n a) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_lam A b) <=>
     CL_Term_Term_bvarsBelow n A /\ CL_Term_Term_bvarsBelow (n + 1) b) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_pi A B) <=>
     CL_Term_Term_bvarsBelow n A /\ CL_Term_Term_bvarsBelow (n + 1) B) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_letE v b) <=>
     CL_Term_Term_bvarsBelow n v /\ CL_Term_Term_bvarsBelow (n + 1) b) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_eqE a b) <=>
     CL_Term_Term_bvarsBelow n a /\ CL_Term_Term_bvarsBelow n b) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_fst e) <=> CL_Term_Term_bvarsBelow n e) /\
  (CL_Term_Term_bvarsBelow n (CL_Term_Term_snd e) <=> CL_Term_Term_bvarsBelow n e) /\
  (CL_Term_Term_bvarsBelow _ CL_Term_Term_prf <=> T)
End

(* Lean: ConLeche.Term.Term.Closed  ConLeche/Verify/Denote/VClosed.lean:40-41 *)
Definition CL_Term_Term_Closed_def:
  CL_Term_Term_Closed v <=> CL_Term_Term_bvarsBelow 0 v
End
