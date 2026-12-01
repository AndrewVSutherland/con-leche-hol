(* UNTRUSTED shared theory: the Hoare triples of Std.Do at the checker monad.
   Lean: ⦃P⦄ c ⦃fun v s' => Q v s'; ⊤⦄  (Std.WP.Triple) with c : CheckCM β = StateT CState (Except CheckError) β.
   Every triple of the T3 closure has this shape (254 occurrences).  Its meaning is proved in Lean
   (harness/t3/TripleCheck.lean, theorem ConLeche.Cached.CL_Triple_CheckCM_meaning; axioms propext, Classical.choice, Quot.sound):
     (⦃P⦄ c ⦃fun v s' => Q v s'; ⊤⦄) ↔ ∀ s, P s → ∀ v s', c s = .ok (v, s') → Q v s'
   HOL defines the triple as the right-hand side: partial correctness of the successful runs. *)
Theory CL_T3Triple
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Definition CL_Triple_CheckCM_def:
  CL_Triple_CheckCM (c : 's -> ('e, 'b # 's) CL_Except) P Q <=>
    !s. P s ==> !v s'. c s = CL_Except_ok (v, s') ==> Q v s'
End

(* Lean: ConLeche.Cached.triple_iff_run (Verify/Cached/Grind.lean:88) is this definition at P = (fun s => s = s₀) *)
Theorem CL_Triple_CheckCM_run:
  CL_Triple_CheckCM c (\s. s = s0) Q <=> !v s'. c s0 = CL_Except_ok (v, s') ==> Q v s'
Proof
  simp [CL_Triple_CheckCM_def]
QED
