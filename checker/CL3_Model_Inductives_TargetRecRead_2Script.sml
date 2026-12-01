Theory CL3_Model_Inductives_TargetRecRead_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CL_Verify_Denote_1 CLT_Kernel_CoreDefs CLT_Term_Subst CLT_Kernel_Level CL_Kernel_ExprOps_1 CLT_Verify_Level
  CL_Term_Subst_1 CL3_Model_Inductives_BlockRecRule_1 CL3_Model_Inductives_TargetRecRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem deepen_open_body[local]:
  CL_Expr_instantiate1 (CL_Expr_instantiateList b xs 1) v 0 =
    CL_Expr_instantiateList b (v :: xs) 0
Proof
  simp [CL_Expr_instantiateList_cons]
QED

Theorem deepen_extend_depth[local]:
  a + (d:num) + 1 = a + (d + 1)
Proof
  decide_tac
QED

(* Specialize each induction hypothesis before simplifying the option cases. *)
fun deepen_ih instances =
  rpt (qpat_x_assum ‘!k xs ys. _ ==> _ ==> _ ==> CL_Verify_denote _ _ _ _ _ = _’
    (fn ih => MAP_EVERY (fn args =>
      let val loc = first_assum ACCEPT_TAC ORELSE
                    (irule CL_Model_LocList_cons >> first_assum ACCEPT_TAC)
      in
        mp_tac (Q.SPECL args ih) >>
        (impl_tac >- first_assum ACCEPT_TAC) >>
        (impl_tac >- loc) >> (impl_tac >- loc) >> disch_tac
      end) instances));

val deepen_here = [‘d’, ‘as1’, ‘as2’];
val deepen_under =
  [‘d + 1’,
   ‘CL_Expr_fvar (B + d) (CL_Expr_instantiateList ty as1 0) :: as1’,
   ‘CL_Expr_fvar (B + n + d) (CL_Expr_instantiateList ty as2 0) :: as2’];

(* Lean: ConLeche.Model.denote_open_deepen  Model_Inductives_TargetRecRead.lean:81 *)
Theorem CL_Model_denote_open_deepen:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (m:num) (k:num). CL_Term_Term_liftN m (acval n psi) k = acval n psi) ==>
    (!(n:num) (B:num) (e:CL_Expr) (d:num) (as1:CL_Expr list) (as2:CL_Expr list).
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l < B) ==>
       CL_Model_LocList B d as1 ==>
       CL_Model_LocList (B + n) d as2 ==>
       CL_Verify_denote acval env phi (B + n + d) (CL_Expr_instantiateList e as2 0) =
         OPTION_MAP (\(x:CL_Term_Term). CL_Term_Term_liftN n x d)
           (CL_Verify_denote acval env phi (B + d) (CL_Expr_instantiateList e as1 0)))
Proof
  rpt gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct
  >- (rpt strip_tac >> rename1 ‘CL_Expr_bvar j’ >> Cases_on ‘j < d’
      >- (‘?ty. CL_Expr_instantiateList (CL_Expr_bvar j) as1 0 =
                  CL_Expr_fvar (B + d - 1 - j) ty’ by metis_tac [CL_Model_LocList_bvar_lt] >>
          ‘?ty. CL_Expr_instantiateList (CL_Expr_bvar j) as2 0 =
                  CL_Expr_fvar (B + n + d - 1 - j) ty’ by metis_tac [CL_Model_LocList_bvar_lt] >>
          ‘B + d - 1 - (B + d - 1 - j) = j’ by decide_tac >>
          ‘B + n + d - 1 - (B + n + d - 1 - j) = j’ by decide_tac >>
          simp [CL_Verify_denote_def, CL_Term_Term_liftN_def]) >>
      ‘d <= j’ by decide_tac >>
      ‘CL_Expr_instantiateList (CL_Expr_bvar j) as1 0 = CL_Expr_bvar (j - d)’
        by metis_tac [CL_Model_LocList_bvar_ge] >>
      ‘CL_Expr_instantiateList (CL_Expr_bvar j) as2 0 = CL_Expr_bvar (j - d)’
        by metis_tac [CL_Model_LocList_bvar_ge] >>
      simp [CL_Verify_denote_def])
  >- (simp [CL_Expr_fvarLeaves_def] >> rpt strip_tac >>
      rename1 ‘CL_Expr_fvar i ty’ >>
      ‘i < B’ by
        (qpat_x_assum ‘!l. _ \/ _ ==> _’ (qspec_then ‘(i,ty)’ mp_tac) >> simp []) >>
      ‘~(B + d - 1 - i < d)’ by decide_tac >>
      ‘B + n + d - 1 - i = B + d - 1 - i + n’ by decide_tac >>
      simp [CL_Expr_instantiateList_def, CL_Verify_denote_def, CL_Term_Term_liftN_def])
  >- simp [CL_Expr_instantiateList_def, CL_Verify_denote_def, CL_Term_Term_liftN_def]
  >- (rpt strip_tac >> simp [CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      rpt CASE_TAC >> simp [])
  >- (asm_simp_tac (srw_ss()) [CL_Expr_fvarLeaves_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> deepen_ih [deepen_here] >>
      asm_simp_tac (srw_ss()) [CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      rpt CASE_TAC >> gvs [CL_Term_Term_liftN_def])
  >- (asm_simp_tac (srw_ss()) [CL_Expr_fvarLeaves_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> rename1 ‘CL_Expr_lam ty b’ >>
      deepen_ih [deepen_here, deepen_under] >>
      asm_simp_tac (srw_ss()) [CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, deepen_open_body,
            deepen_extend_depth, CL_Model_LocList_cons] >>
      rpt CASE_TAC >> gvs [CL_Term_Term_liftN_def])
  >- (asm_simp_tac (srw_ss()) [CL_Expr_fvarLeaves_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> rename1 ‘CL_Expr_forallE ty b’ >>
      deepen_ih [deepen_here, deepen_under] >>
      asm_simp_tac (srw_ss()) [CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, deepen_open_body,
            deepen_extend_depth, CL_Model_LocList_cons] >>
      rpt CASE_TAC >> gvs [CL_Term_Term_liftN_def])
  >- (asm_simp_tac (srw_ss()) [CL_Expr_fvarLeaves_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> rename1 ‘CL_Expr_letE ty v b’ >>
      deepen_ih [deepen_here, deepen_under] >>
      asm_simp_tac (srw_ss()) [CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, deepen_open_body,
            deepen_extend_depth, CL_Model_LocList_cons] >>
      rpt CASE_TAC >> gvs [CL_Term_Term_liftN_def])
  >- (Cases >> rpt strip_tac >>
      simp [CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      IF_CASES_TAC >>
      simp [CL_Term_Term_liftN_def, CL_Model_natLitT_liftN_gen, CL_Model_charListT_liftN_gen])
  >- (asm_simp_tac (srw_ss()) [CL_Expr_fvarLeaves_def] >>
      rpt strip_tac >> deepen_ih [deepen_here] >>
      asm_simp_tac (srw_ss()) [CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      rpt CASE_TAC >> gvs [CL_Verify_projNV_liftN])
QED
