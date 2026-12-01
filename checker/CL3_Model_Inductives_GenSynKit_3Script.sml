Theory CL3_Model_Inductives_GenSynKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL3_Verify_Denote_Lemmas_1 CL3_Model_IndPointKit_1 CL3_Term_Syntax_1 CL3_Term_Syntax_2
  CL3_Model_Inductives_GenSynKit_1 CL3_Model_Inductives_GenSynKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem mkAppN_nonempty_ne_head[local]:
  !f xs. xs <> [] ==> CL_Term_Term_mkAppN f xs <> f
Proof
  gen_tac >> Cases_on `xs` >> simp [CL_Term_Term_mkAppN_def] >>
  strip_tac >>
  mp_tac (Q.SPECL [`t`, `CL_Term_Term_app f h`] CL_Model_sizeOf_le_mkAppN) >>
  asm_rewrite_tac [] >> simp [CL_Term_Term_size_def]
QED

Theorem mkAppN_shorter_ne[local]:
  !f xs ys. LENGTH xs < LENGTH ys ==>
    CL_Term_Term_mkAppN f xs <> CL_Term_Term_mkAppN f ys
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  qabbrev_tac `n = LENGTH ys - LENGTH xs` >>
  `LENGTH (DROP n ys) = LENGTH xs` by
    (simp [LENGTH_DROP, Abbr `n`] >> decide_tac) >>
  `ys <> []` by (strip_tac >> fs []) >>
  `TAKE n ys <> []` by (simp [TAKE_EQ_NIL, Abbr `n`] >> decide_tac) >>
  `CL_Term_Term_mkAppN f xs =
   CL_Term_Term_mkAppN (CL_Term_Term_mkAppN f (TAKE n ys)) (DROP n ys)` by
    metis_tac [TAKE_DROP, CL_Term_Term_mkAppN_append] >>
  metis_tac [CL_Term_Term_mkAppN_inj, mkAppN_nonempty_ne_head]
QED

(* Lean: ConLeche.Term.Term.mkAppN_inj_head  Model_Inductives_GenSynKit.lean:148 *)
Theorem CL_Term_Term_mkAppN_inj_head:
  !(f:CL_Term_Term) (ass:CL_Term_Term list) (bs:CL_Term_Term list).
    CL_Term_Term_mkAppN f ass = CL_Term_Term_mkAppN f bs ==> ass = bs
Proof
  rpt strip_tac >>
  `LENGTH ass = LENGTH bs` suffices_by metis_tac [CL_Term_Term_mkAppN_inj] >>
  CCONTR_TAC >>
  `LENGTH ass < LENGTH bs \/ LENGTH bs < LENGTH ass` by decide_tac >>
  metis_tac [mkAppN_shorter_ne]
QED
