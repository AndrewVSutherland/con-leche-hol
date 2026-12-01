Theory CLT_Term_Syntax
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.BConst  ConLeche/Term/Syntax.lean:121-185 *)
Datatype:
  CL_Term_BConst =
    CL_Term_BConst_nat
  | CL_Term_BConst_natZero
  | CL_Term_BConst_natSucc
  | CL_Term_BConst_natRec
  | CL_Term_BConst_punit
  | CL_Term_BConst_punitUnit
  | CL_Term_BConst_psigma
  | CL_Term_BConst_psigmaMk
  | CL_Term_BConst_empty
  | CL_Term_BConst_emptyRec
  | CL_Term_BConst_quot
  | CL_Term_BConst_quotMk
  | CL_Term_BConst_quotLift
  | CL_Term_BConst_quotInd
  | CL_Term_BConst_quotSound
  | CL_Term_BConst_propext
  | CL_Term_BConst_choice
  | CL_Term_BConst_lfpFam
  | CL_Term_BConst_lfpTuple num
End

(* Lean: ConLeche.Term.Term  ConLeche/Term/Syntax.lean:187-219 *)
Datatype:
  CL_Term_Term =
    CL_Term_Term_bvar num
  | CL_Term_Term_sort num
  | CL_Term_Term_const CL_Term_BConst (num list)
  | CL_Term_Term_app CL_Term_Term CL_Term_Term
  | CL_Term_Term_lam CL_Term_Term CL_Term_Term
  | CL_Term_Term_pi CL_Term_Term CL_Term_Term
  | CL_Term_Term_letE CL_Term_Term CL_Term_Term
  | CL_Term_Term_eqE CL_Term_Term CL_Term_Term
  | CL_Term_Term_fst CL_Term_Term
  | CL_Term_Term_snd CL_Term_Term
  | CL_Term_Term_prf
End

(* Lean: ConLeche.Term.instInhabitedTerm  ConLeche/Term/Syntax.lean:219-219 *)
Definition CL_Term_instInhabitedTerm_def:
  CL_Term_instInhabitedTerm = CL_Term_Term_bvar 0
End

(* Lean: ConLeche.Term.Term.mkAppN  ConLeche/Term/Syntax.lean:223-226 *)
Definition CL_Term_Term_mkAppN_def:
  CL_Term_Term_mkAppN f [] = f /\
  CL_Term_Term_mkAppN f (a :: ass) = CL_Term_Term_mkAppN (CL_Term_Term_app f a) ass
End
