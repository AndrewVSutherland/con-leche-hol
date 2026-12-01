Theory CL3_Verify_Cached_GuardsC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Cached_ExprOpsC CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Discharge the cut and cache-hit branches; on a miss, turn gray into seen. *)
Theorem leaves_walk_finish[local]:
  !e G acc seen r.
    CL_Expr_SeenInv G acc seen /\
    (!y. G y ==> CL_Expr_sizeF e < CL_Expr_sizeF y) /\
    ((!(l:num # CL_Expr). MEM l (CL_Expr_leavesEr (FST r)) <=>
          MEM l (CL_Expr_leavesEr acc) \/ MEM l (CL_Expr_fvarLeaves e)) /\
     CL_Expr_SeenInv (\y. G y \/ y = e) (FST r) (SND r)) ==>
    let p = if CL_Expr_fvarB e = 0 then (acc,seen) else
              case FLOOKUP seen e of NONE => r | SOME _ => (acc,seen)
    in
      (!l. MEM l (CL_Expr_leavesEr (FST p)) <=>
         MEM l (CL_Expr_leavesEr acc) \/ MEM l (CL_Expr_fvarLeaves e)) /\
      CL_Expr_SeenInv G (FST p) (SND p)
Proof
  rpt gen_tac >> strip_tac >> simp [LET_THM] >> IF_CASES_TAC
  >- (‘CL_Expr_fvarLeaves e = []’ by
        (irule CL_Expr_fvarLeaves_nil_of_fvarsBelow_zero >>
         irule CL_Expr_fvarB_le >> simp []) >> simp []) >>
  Cases_on ‘FLOOKUP seen e’ >> simp []
  >- (irule CL_Expr_SeenInv_dropGray >> qexists_tac ‘e’ >>
      asm_rewrite_tac [] >> metis_tac []) >>
  qpat_x_assum ‘CL_Expr_SeenInv G acc seen’
    (mp_tac o REWRITE_RULE [CL_Expr_SeenInv_def]) >>
  disch_then (qspecl_then [‘e’,‘x’] mp_tac) >> simp [] >>
  metis_tac [DECIDE ``!(n:num). ~(n < n)``]
QED

Theorem leaves_walk_gray_size[local]:
  !e G c.
    (!y. G y ==> CL_Expr_sizeF e < CL_Expr_sizeF y) /\
    CL_Expr_sizeF c < CL_Expr_sizeF e ==>
    !y. G y \/ y = e ==> CL_Expr_sizeF c < CL_Expr_sizeF y
Proof
  metis_tac [DECIDE ``!(a:num) b c. a < b /\ b < c ==> a < c``]
QED

Theorem leaves_walk_gray_cons[local]:
  CL_Expr_SeenInv G acc seen ==>
  CL_Expr_SeenInv (\y. G y \/ y = e) ((i,t)::acc) (seen |+ (e,()))
Proof
  strip_tac >> irule CL_Expr_SeenInv_mono >>
  qexistsl_tac [‘\y. G y \/ y = e’, ‘acc’] >>
  simp [CL_Expr_leavesEr_cons, CL_Expr_SeenInv_insertGray]
QED


(* Lean: ConLeche.Expr.fvarLeavesGoC_spec  Verify_Cached_GuardsC.lean:254 *)
Theorem CL_Expr_fvarLeavesGoC_spec:
  !(e:CL_Expr) (G:CL_Expr -> bool) (acc:(num # CL_Expr) list) (seen:(CL_Expr |-> unit)).
    CL_Expr_SeenInv G acc seen ==>
    (!(y:CL_Expr). G y ==> CL_Expr_sizeF e < CL_Expr_sizeF y) ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_leavesEr (FST (CL_Expr_fvarLeavesGoC acc seen e))) <=>
         MEM l (CL_Expr_leavesEr acc) \/ MEM l (CL_Expr_fvarLeaves e)) /\
    CL_Expr_SeenInv G (FST (CL_Expr_fvarLeavesGoC acc seen e)) (SND (CL_Expr_fvarLeavesGoC acc seen e))
Proof
  let
    val acc = ``acc:(num # CL_Expr) list``
    (* Thread each child’s output into the next child’s induction hypothesis. *)
    fun run parent start children =
      let
        val gray = ``\y:CL_Expr. G y \/ y = ^parent``
        val seen = ``seen |+ (^parent, ())``
        fun inv a s = ``CL_Expr_SeenInv ^gray ^a ^s``
        fun steps a s mems [] =
              SIMP_TAC (srw_ss())
                (ASSUME (inv a s) :: mems @
                 [CL_Expr_fvarLeaves_def, CL_Expr_leavesEr_cons, MEM_APPEND]) >>
              POP_ASSUM_LIST (K ALL_TAC) >> metis_tac []
          | steps a s mems (c::cs) =
              let
                val p = ``CL_Expr_fvarLeavesGoC ^a ^s ^c``
                val a' = ``FST ^p``
                val s' = ``SND ^p``
                val less = ``CL_Expr_sizeF ^c < CL_Expr_sizeF ^parent``
                val bound = ``!y. G y ==> CL_Expr_sizeF ^parent < CL_Expr_sizeF y``
                val size = ``!y. (G y \/ y = ^parent) ==>
                                 CL_Expr_sizeF ^c < CL_Expr_sizeF y``
                val mem = ``!l. MEM l (CL_Expr_leavesEr ^a') <=>
                                MEM l (CL_Expr_leavesEr ^a) \/
                                MEM l (CL_Expr_fvarLeaves ^c)``
                val spec = ``^mem /\ ^(inv a' s')``
              in
                SUBGOAL_THEN less ASSUME_TAC
                >- (POP_ASSUM_LIST (K ALL_TAC) >> simp [CL_Expr_sizeF_def] >> decide_tac) >>
                ASSUME_TAC (MP (SPECL [parent, ``G:CL_Expr -> bool``, c]
                                     leaves_walk_gray_size)
                               (CONJ (ASSUME bound) (ASSUME less))) >>
                SUBGOAL_THEN spec STRIP_ASSUME_TAC
                >- first_assum (fn ih =>
                     ACCEPT_TAC (MP (MP (BETA_RULE (SPECL [gray,a,s] ih))
                                          (ASSUME (inv a s))) (ASSUME size))) >>
                steps a' s' (ASSUME mem :: mems) cs
              end
      in
        SUBGOAL_THEN (inv start seen) ASSUME_TAC
        >- simp [CL_Expr_SeenInv_insertGray, leaves_walk_gray_cons] >>
        steps start seen [] children
      end
  in
    Induct >> rpt gen_tac >> disch_tac >> disch_tac >>
    ONCE_REWRITE_TAC [CL_Expr_fvarLeavesGoC_def] >>
    SIMP_TAC bool_ss [CL_Expr_case_def, LET_THM, pairTheory.UNCURRY] >>
    match_mp_tac (SIMP_RULE bool_ss [LET_THM] leaves_walk_finish) >>
    asm_rewrite_tac [] >>
    TRY (simp [CL_Expr_fvarLeaves_def, CL_Expr_SeenInv_insertGray] >> NO_TAC)
    >~ [‘CL_Expr_fvar i t’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_fvar i t)’ >> run ``CL_Expr_fvar i t`` ``((i,t)::acc):(num # CL_Expr) list`` [``t:CL_Expr``])
    >~ [‘CL_Expr_app t b’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_app t b)’ >> run ``CL_Expr_app t b`` acc [``t:CL_Expr``, ``b:CL_Expr``])
    >~ [‘CL_Expr_lam t b’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_lam t b)’ >> run ``CL_Expr_lam t b`` acc [``t:CL_Expr``, ``b:CL_Expr``])
    >~ [‘CL_Expr_forallE t b’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_forallE t b)’ >> run ``CL_Expr_forallE t b`` acc [``t:CL_Expr``, ``b:CL_Expr``])
    >~ [‘CL_Expr_letE t v b’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_letE t v b)’ >> run ``CL_Expr_letE t v b`` acc [``t:CL_Expr``, ``v:CL_Expr``, ``b:CL_Expr``])
    >~ [‘CL_Expr_proj n i t’] >-
      (rename1 ‘CL_Expr_fvarLeaves (CL_Expr_proj n i t)’ >> run ``CL_Expr_proj n i t`` acc [``t:CL_Expr``])
  end
QED
