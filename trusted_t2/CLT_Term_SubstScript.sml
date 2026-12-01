Theory CLT_Term_Subst
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.liftN  ConLeche/Term/Subst.lean:28-40 *)
Definition CL_Term_Term_liftN_def:
  CL_Term_Term_liftN n (CL_Term_Term_bvar i) k = CL_Term_Term_bvar (if i < k then i else i + n) /\
  CL_Term_Term_liftN n (CL_Term_Term_sort u) _ = CL_Term_Term_sort u /\
  CL_Term_Term_liftN n (CL_Term_Term_const c us) _ = CL_Term_Term_const c us /\
  CL_Term_Term_liftN n (CL_Term_Term_app f a) k =
    CL_Term_Term_app (CL_Term_Term_liftN n f k) (CL_Term_Term_liftN n a k) /\
  CL_Term_Term_liftN n (CL_Term_Term_lam A b) k =
    CL_Term_Term_lam (CL_Term_Term_liftN n A k) (CL_Term_Term_liftN n b (k + 1)) /\
  CL_Term_Term_liftN n (CL_Term_Term_pi A B) k =
    CL_Term_Term_pi (CL_Term_Term_liftN n A k) (CL_Term_Term_liftN n B (k + 1)) /\
  CL_Term_Term_liftN n (CL_Term_Term_letE v b) k =
    CL_Term_Term_letE (CL_Term_Term_liftN n v k) (CL_Term_Term_liftN n b (k + 1)) /\
  CL_Term_Term_liftN n (CL_Term_Term_eqE a b) k =
    CL_Term_Term_eqE (CL_Term_Term_liftN n a k) (CL_Term_Term_liftN n b k) /\
  CL_Term_Term_liftN n (CL_Term_Term_fst e) k = CL_Term_Term_fst (CL_Term_Term_liftN n e k) /\
  CL_Term_Term_liftN n (CL_Term_Term_snd e) k = CL_Term_Term_snd (CL_Term_Term_liftN n e k) /\
  CL_Term_Term_liftN n CL_Term_Term_prf _ = CL_Term_Term_prf
End

(* Lean: ConLeche.Term.Term.inst  ConLeche/Term/Subst.lean:45-59 *)
Definition CL_Term_Term_inst_def:
  CL_Term_Term_inst (CL_Term_Term_bvar i) a k =
    (if i < k then
       CL_Term_Term_bvar i
     else if i = k then
       CL_Term_Term_liftN k a 0
     else
       CL_Term_Term_bvar (i - 1)) /\
  CL_Term_Term_inst (CL_Term_Term_sort u) _ _ = CL_Term_Term_sort u /\
  CL_Term_Term_inst (CL_Term_Term_const c us) _ _ = CL_Term_Term_const c us /\
  CL_Term_Term_inst (CL_Term_Term_app f b) a k =
    CL_Term_Term_app (CL_Term_Term_inst f a k) (CL_Term_Term_inst b a k) /\
  CL_Term_Term_inst (CL_Term_Term_lam A b) a k =
    CL_Term_Term_lam (CL_Term_Term_inst A a k) (CL_Term_Term_inst b a (k + 1)) /\
  CL_Term_Term_inst (CL_Term_Term_pi A B) a k =
    CL_Term_Term_pi (CL_Term_Term_inst A a k) (CL_Term_Term_inst B a (k + 1)) /\
  CL_Term_Term_inst (CL_Term_Term_letE v b) a k =
    CL_Term_Term_letE (CL_Term_Term_inst v a k) (CL_Term_Term_inst b a (k + 1)) /\
  CL_Term_Term_inst (CL_Term_Term_eqE b c) a k =
    CL_Term_Term_eqE (CL_Term_Term_inst b a k) (CL_Term_Term_inst c a k) /\
  CL_Term_Term_inst (CL_Term_Term_fst e) a k = CL_Term_Term_fst (CL_Term_Term_inst e a k) /\
  CL_Term_Term_inst (CL_Term_Term_snd e) a k = CL_Term_Term_snd (CL_Term_Term_inst e a k) /\
  CL_Term_Term_inst CL_Term_Term_prf _ _ = CL_Term_Term_prf
End
