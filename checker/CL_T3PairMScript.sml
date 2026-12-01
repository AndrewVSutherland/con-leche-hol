(* UNTRUSTED shared theory: the monad `PairM rel` of ConLeche/Verify/PairM.lean:43 at its only instance
   M1 = M2 = CheckM, rel = refinesRel (Verify/Mono.lean:26, `R := MRefines`).
   Lean: PairM rel α := {pq : M1 α × M2 α // rel.R pq.1 pq.2}.  HOL: the pair of the two computations; the subtype's property
   is the predicate CL_PairM_ok (a hypothesis for every quantified PairM value: data + predicate, as for FEnv and FueledM). *)
Theory CL_T3PairM
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: rel.R pq.1 pq.2 with rel = refinesRel, i.e. MRefines pq.1 pq.2 = ∀ v, pq.1 = .ok v → pq.2 = .ok v  (Verify/Mono.lean:20) *)
Definition CL_PairM_ok_def:
  CL_PairM_ok (p : (CL_CheckError, 'a) CL_Except # (CL_CheckError, 'a) CL_Except) <=>
    !v. FST p = CL_Except_ok v ==> SND p = CL_Except_ok v
End

(* Lean: instance : Monad (PairM rel), MonadExceptOf CheckError (PairM rel)  (Verify/PairM.lean:50-60) *)
Definition CL_PairM_pure_def:
  CL_PairM_pure a = (CL_Except_ok a, CL_Except_ok a)
End

Definition CL_PairM_bind_def:
  CL_PairM_bind x f = (CL_Except_bind (FST x) (\a. FST (f a)), CL_Except_bind (SND x) (\a. SND (f a)))
End

Definition CL_PairM_throw_def:
  CL_PairM_throw e = (CL_Except_error e, CL_Except_error e)
End

Theorem CL_PairM_ok_pure:
  CL_PairM_ok (CL_PairM_pure a)
Proof
  simp [CL_PairM_ok_def, CL_PairM_pure_def]
QED

Theorem CL_PairM_ok_throw:
  CL_PairM_ok (CL_PairM_throw e)
Proof
  simp [CL_PairM_ok_def, CL_PairM_throw_def]
QED

Theorem CL_PairM_ok_bind:
  CL_PairM_ok x /\ (!a. CL_PairM_ok (f a)) ==> CL_PairM_ok (CL_PairM_bind x f)
Proof
  rw [CL_PairM_ok_def, CL_PairM_bind_def, CL_Except_bind_ok] >> metis_tac []
QED
