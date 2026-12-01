Theory CL3_Verify_Cached_Grind_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Core CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Runs  Verify_Cached_Grind.lean:109 *)
Definition CL_Cached_Runs_def:
  (CL_Cached_Runs : (num -> (CL_CheckError, 'alpha) CL_Except) -> 'alpha -> bool)
    (p:num -> (CL_CheckError, 'alpha) CL_Except)
    (v:'alpha) <=>
    ?(FF:num). p FF = CL_Except_ok v
End

(* Lean: ConLeche.Cached.Runs.pure  Verify_Cached_Grind.lean:113 *)
Theorem CL_Cached_Runs_pure:
  !(a:'alpha). CL_Cached_Runs (CL_FueledM_pure a) a
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_pure_def]
QED

(* Lean: ConLeche.Cached.Runs.bind  Verify_Cached_Grind.lean:115 *)
Theorem CL_Cached_Runs_bind:
  !(x:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok x ==>
    (!(f:'alpha -> num -> (CL_CheckError, 'beta) CL_Except).
       (!(a0:'alpha). CL_FueledM_ok (f a0)) ==>
       (!(a:'alpha) (b:'beta).
          CL_Cached_Runs x a ==> CL_Cached_Runs (f a) b ==> CL_Cached_Runs (CL_FueledM_bind x f) b))
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def] >>
  rename1 `x fuel1 = CL_Except_ok a` >>
  rename1 `f a fuel2 = CL_Except_ok b` >>
  `x (MAX fuel1 fuel2) = CL_Except_ok a` by metis_tac [MAX_LE, LESS_EQ_REFL] >>
  `f a (MAX fuel1 fuel2) = CL_Except_ok b` by metis_tac [MAX_LE, LESS_EQ_REFL] >>
  qexists_tac `MAX fuel1 fuel2` >>
  simp [CL_FueledM_bind_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.Runs.pure_eq  Verify_Cached_Grind.lean:125 *)
Theorem CL_Cached_Runs_pure_eq:
  !(a:'alpha) (b:'alpha). CL_Cached_Runs (CL_FueledM_pure a) b <=> a = b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_pure_def]
QED

(* Lean: ConLeche.Cached.Runs.bind_eq  Verify_Cached_Grind.lean:132 *)
Theorem CL_Cached_Runs_bind_eq:
  !(x:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok x ==>
    (!(f:'alpha -> num -> (CL_CheckError, 'beta) CL_Except).
       (!(a0:'alpha). CL_FueledM_ok (f a0)) ==>
       (!(a:'alpha) (b:'beta).
          CL_Cached_Runs x a ==> (CL_Cached_Runs (CL_FueledM_bind x f) b <=> CL_Cached_Runs (f a) b)))
Proof
  rpt (gen_tac ORELSE disch_tac) >> eq_tac
  >- (fs [CL_Cached_Runs_def] >> strip_tac >>
      rename1 `x fuel1 = CL_Except_ok a` >>
      rename1 `CL_FueledM_bind x f fuel2 = CL_Except_ok b` >>
      `CL_FueledM_ok (CL_FueledM_bind x f)` by metis_tac [CL_FueledM_ok_bind] >>
      `x (MAX fuel1 fuel2) = CL_Except_ok a`
        by metis_tac [CL_FueledM_ok_def, MAX_LE, LESS_EQ_REFL] >>
      `CL_FueledM_bind x f (MAX fuel1 fuel2) = CL_Except_ok b`
        by metis_tac [CL_FueledM_ok_def, MAX_LE, LESS_EQ_REFL] >>
      qexists_tac `MAX fuel1 fuel2` >>
      qpat_x_assum `CL_FueledM_bind x f (MAX fuel1 fuel2) = CL_Except_ok b` mp_tac >>
      simp [CL_FueledM_bind_def, CL_Except_bind_simps])
  >- metis_tac [CL_Cached_Runs_bind]
QED

(* Lean: ConLeche.Cached.FueledM.pure_bind_eq  Verify_Cached_Grind.lean:158 *)
Theorem CL_Cached_FueledM_pure_bind_eq:
  !(a:'alpha) (g:'alpha -> num -> (CL_CheckError, 'beta) CL_Except).
    (!(a0:'alpha). CL_FueledM_ok (g a0)) ==> CL_FueledM_bind (CL_FueledM_pure a) g = g a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.liftFueled_some_bind  Verify_Cached_Grind.lean:161 *)
Theorem CL_Cached_liftFueled_some_bind:
  !(w:CL_String) (a:'alpha) (g:'alpha -> num -> (CL_CheckError, 'beta) CL_Except).
    (!(a0:'alpha). CL_FueledM_ok (g a0)) ==> CL_FueledM_bind (CL_liftFueled_FueledM w (SOME a)) g = g a
Proof
  simp [CL_liftFueled_FueledM_def, CL_Cached_FueledM_pure_bind_eq]
QED
