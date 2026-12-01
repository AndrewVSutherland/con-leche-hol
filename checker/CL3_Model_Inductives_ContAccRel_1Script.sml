Theory CL3_Model_Inductives_ContAccRel_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT3_Kernel_Inductives_Positivity CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem frame_oEL_append[local]:
  !j xs ys. oEL j (xs ++ ys) =
    if j < LENGTH xs then oEL j xs else oEL (j - LENGTH xs) ys
Proof
  rpt gen_tac >> rw [oEL_THM, EL_APPEND1, EL_APPEND2] >> fs [NOT_LESS] >>
  rw [EL_APPEND2] >> decide_tac
QED

Theorem frame_oEL_bound[local]:
  oEL j xs = SOME x ==> j < LENGTH xs
Proof
  simp [oEL_EQ_EL]
QED

(* Lean: ConLeche.Model.holeQ_frame_iff  Model_Inductives_ContAccRel.lean:50 *)
Theorem CL_Model_holeQ_frame_iff:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (news:CL_NestHole list) (i:num) (n:num).
    CL_Model_HoleQ ctx (REVERSE news ++ prog) (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH news) i n <=>
      (?(j:num) (hk:CL_NestHole). oEL j news = SOME hk /\ i = LENGTH news - 1 - j /\ n = hk.nIdx) \/
      LENGTH news <= i /\ CL_Model_HoleQ ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog)) (i - LENGTH news) n
Proof
  simp [CL_Model_HoleQ_def, CL_NestCtx_hiAt_def, REVERSE_APPEND, frame_oEL_append] >>
  rpt gen_tac >> eq_tac >> strip_tac
  >- (disj2_tac >> conj_tac >- decide_tac >> disj1_tac >> qexists_tac `t` >> simp [])
  >- (qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
      Cases_on `j < LENGTH prog` >> asm_simp_tac bool_ss [] >> strip_tac
      >- (disj2_tac >> conj_tac >- decide_tac >> disj2_tac >>
          qexistsl_tac [`j`, `hk`] >> simp [])
      >> drule frame_oEL_bound >> strip_tac >> disj1_tac >>
      qexistsl_tac [`j - LENGTH prog`, `hk`] >> simp [])
  >- (drule frame_oEL_bound >> strip_tac >> disj2_tac >>
      qexistsl_tac [`LENGTH prog + j`, `hk`] >> simp [])
  >- (disj1_tac >> qexists_tac `t` >> simp [])
  >> drule frame_oEL_bound >> strip_tac >> disj2_tac >>
  qexistsl_tac [`j`, `hk`] >> simp []
QED
