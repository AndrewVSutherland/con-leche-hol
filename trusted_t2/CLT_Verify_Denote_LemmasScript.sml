Theory CLT_Verify_Denote_Lemmas
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.DenoteSpine  ConLeche/Verify/Denote/Lemmas.lean:140-148 *)
Inductive CL_Verify_DenoteSpine:
[CL_Verify_DenoteSpine_nil:]
  (CL_Verify_DenoteSpine acval env phi d [] [])
[CL_Verify_DenoteSpine_cons:]
  (!a v ass vs.
     CL_Verify_denote acval env phi d a = SOME v /\ CL_Verify_DenoteSpine acval env phi d ass vs ==>
     CL_Verify_DenoteSpine acval env phi d (a :: ass) (v :: vs))
End
