Theory CL3_Semantics_Interp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Semantics_Interp CLT_Term_Syntax CLT_SetTheory_Core CLT_SetModel_Value CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Graphs CL3_Term_Syntax_1 CL3_Term_Syntax_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.cons_zero  Semantics_Interp.lean:66 *)
Theorem CL_Semantics_cons_zero:
  !(x:'V) (rho:num -> 'V). CL_Semantics_cons x rho 0 = x
Proof
  simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.cons_succ  Semantics_Interp.lean:67 *)
Theorem CL_Semantics_cons_succ:
  !(x:'V) (rho:num -> 'V) (i:num). CL_Semantics_cons x rho (i + 1) = rho i
Proof
  simp [GSYM ADD1, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.interp_const  Semantics_Interp.lean:151 *)
Theorem CL_Semantics_interp_const:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (c:CL_Term_BConst) (us:num list).
       CL_Semantics_interp L rho (CL_Term_Term_const c us) = CL_SetModel_bval L c us)
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_eqE  Semantics_Interp.lean:163 *)
Theorem CL_Semantics_interp_eqE:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (a:CL_Term_Term) (b:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Term_Term_eqE a b) =
         CL_SetTheory_eqv L (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho b))
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_fst  Semantics_Interp.lean:165 *)
Theorem CL_Semantics_interp_fst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (e:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Term_Term_fst e) = CL_SetTheory_sfst L (CL_Semantics_interp L rho e))
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_snd  Semantics_Interp.lean:167 *)
Theorem CL_Semantics_interp_snd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (e:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Term_Term_snd e) = CL_SetTheory_ssnd L (CL_Semantics_interp L rho e))
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_prf  Semantics_Interp.lean:169 *)
Theorem CL_Semantics_interp_prf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(rho:num -> 'V). CL_Semantics_interp L rho CL_Term_Term_prf = CL_SetTheory_pt L)
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_mkAppN_foldl  Semantics_Interp.lean:172 *)
Theorem CL_Semantics_interp_mkAppN_foldl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (f:CL_Term_Term) (es:CL_Term_Term list).
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f es) =
         FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho f) (MAP (CL_Semantics_interp L rho) es))
Proof
  rpt strip_tac >> qid_spec_tac `f` >> Induct_on `es` >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def]
QED
