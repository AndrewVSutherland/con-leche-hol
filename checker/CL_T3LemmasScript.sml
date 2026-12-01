(* UNTRUSTED helper lemmas for T3 proofs: the checker monad (Except, StateT over Except) and hash containers as finite maps.
   Everything here is proved from the trusted definitions of CLT3_Prelude; nothing is assumed. *)
Theory CL_T3Lemmas
Ancestors list option arithmetic words integer finite_map pred_set gcd string CLT_Prelude CLT3_Prelude CLT3_Kernel_FEnv
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_Except_bind_simps:
  CL_Except_bind (CL_Except_error e) f = CL_Except_error e /\
  CL_Except_bind (CL_Except_ok a) f = f a
Proof
  simp [CL_Except_bind_def]
QED

Theorem CL_Except_bind_ok:
  CL_Except_bind m f = CL_Except_ok r <=> ?a. m = CL_Except_ok a /\ f a = CL_Except_ok r
Proof
  Cases_on ‘m’ >> simp [CL_Except_bind_def]
QED

Theorem CL_Except_bind_error:
  CL_Except_bind m f = CL_Except_error e <=>
  m = CL_Except_error e \/ ?a. m = CL_Except_ok a /\ f a = CL_Except_error e
Proof
  Cases_on ‘m’ >> simp [CL_Except_bind_def]
QED

Theorem CL_Except_isOk_eq:
  CL_Except_isOk m <=> ?a. m = CL_Except_ok a
Proof
  Cases_on ‘m’ >> simp [CL_Except_isOk_def]
QED

(* running a monadic action on a state: `m s` *)
Theorem CL_StateT_pure_apply:
  CL_StateT_pure a s = CL_Except_ok (a, s)
Proof
  simp [CL_StateT_pure_def]
QED

Theorem CL_StateT_throw_apply:
  CL_StateT_throw e s = CL_Except_error e
Proof
  simp [CL_StateT_throw_def, CL_Except_bind_def]
QED

Theorem CL_StateT_get_apply:
  CL_StateT_get s = CL_Except_ok (s, s)
Proof
  simp [CL_StateT_get_def]
QED

Theorem CL_StateT_modifyGet_apply:
  CL_StateT_modifyGet f s = CL_Except_ok (f s)
Proof
  simp [CL_StateT_modifyGet_def]
QED

Theorem CL_StateT_modify_apply:
  CL_StateT_modify f s = CL_Except_ok ((), f s)
Proof
  simp [CL_StateT_modify_def, CL_StateT_modifyGet_def]
QED

Theorem CL_StateT_bind_apply:
  CL_StateT_bind m f s =
    case m s of CL_Except_error e => CL_Except_error e | CL_Except_ok (a, s1) => f a s1
Proof
  simp [CL_StateT_bind_def, CL_Except_bind_def] >> namedCases_on ‘m s’ ["err", "p"] >> simp [] >>
  PairCases_on ‘p’ >> simp []
QED

(* inversion of one bind: use these to walk through a `do` block one line at a time *)
Theorem CL_StateT_bind_ok:
  CL_StateT_bind m f s = CL_Except_ok r <=>
  ?a s1. m s = CL_Except_ok (a, s1) /\ f a s1 = CL_Except_ok r
Proof
  simp [CL_StateT_bind_apply] >> namedCases_on ‘m s’ ["err", "p"] >> simp [] >>
  PairCases_on ‘p’ >> simp []
QED

Theorem CL_StateT_bind_error:
  CL_StateT_bind m f s = CL_Except_error e <=>
  m s = CL_Except_error e \/ ?a s1. m s = CL_Except_ok (a, s1) /\ f a s1 = CL_Except_error e
Proof
  simp [CL_StateT_bind_apply] >> namedCases_on ‘m s’ ["err", "p"] >> simp [] >>
  PairCases_on ‘p’ >> simp []
QED

Theorem CL_StateT_bind_pure:
  CL_StateT_bind (CL_StateT_pure a) f = f a
Proof
  simp [FUN_EQ_THM, CL_StateT_bind_apply, CL_StateT_pure_apply]
QED

Theorem CL_StateT_bind_throw:
  CL_StateT_bind (CL_StateT_throw e) f = CL_StateT_throw e
Proof
  simp [FUN_EQ_THM, CL_StateT_bind_apply, CL_StateT_throw_apply]
QED

Theorem CL_StateT_bind_assoc:
  CL_StateT_bind (CL_StateT_bind m f) g = CL_StateT_bind m (\a. CL_StateT_bind (f a) g)
Proof
  simp [FUN_EQ_THM, CL_StateT_bind_apply] >> rpt gen_tac >> namedCases_on ‘m x’ ["err", "p"] >> simp [] >>
  PairCases_on ‘p’ >> simp []
QED

(* an `if` or `case` in front of the state argument *)
Theorem CL_StateT_if_apply:
  (if b then m else n) s = if b then m s else n s
Proof
  rw []
QED

(* Std.HashSet α = (α |-> unit): `s.contains x` is `x IN FDOM s`, `s.insert y` is `s |+ (y, ())` *)
Theorem CL_HashSet_contains_insert:
  x IN FDOM ((s : 'a |-> unit) |+ (y, ())) <=> x = y \/ x IN FDOM s
Proof
  simp [FDOM_FUPDATE]
QED

Theorem CL_HashSet_contains_empty:
  ~(x IN FDOM (FEMPTY : 'a |-> unit))
Proof
  simp []
QED

Theorem CL_HashSet_ext:
  (s : 'a |-> unit) = t <=> FDOM s = FDOM t
Proof
  eq_tac >> rw [] >> simp [GSYM fmap_EQ_THM]
QED

(* Std.HashMap: getD *)
Theorem CL_HashMap_getD_insert:
  CL_HashMap_getD (m |+ (k, v)) k' d = if k' = k then v else CL_HashMap_getD m k' d
Proof
  rw [CL_HashMap_getD_def, FLOOKUP_UPDATE, CL_Option_getD_def]
QED

Theorem CL_HashMap_getD_empty:
  CL_HashMap_getD FEMPTY k d = d
Proof
  simp [CL_HashMap_getD_def, CL_Option_getD_def]
QED

Theorem CL_HashMap_size_insert:
  CARD (FDOM (m |+ (k, v))) = if k IN FDOM m then CARD (FDOM m) else CARD (FDOM m) + 1
Proof
  rw [FDOM_FUPDATE, ADD1] >> gvs [ABSORPTION_RWT]
QED

(* Lean's `FEnv` carries two proof fields, `natLit_eq` and `strLit_eq`; the HOL record has the data fields only.
   A Lean lemma about an arbitrary `fe : FEnv` whose proof uses those fields gets the hypothesis `CL_FEnv_ok fe` in HOL
   (docs/check_t3/ERASED_USERS.txt, part D); the functions that build an `FEnv` preserve it. *)
Definition CL_FEnv_ok_def:
  CL_FEnv_ok (fe:CL_FEnv) <=>
    ((fe.natLit <=> CL_natLitStoredBy (CL_findIn fe.idx fe.base fe.ovl)) /\
     (fe.strLit <=> CL_strLitStoredBy (CL_findIn fe.idx fe.base fe.ovl)))
End

Theorem CL_FEnv_ok_ofParts:
  CL_FEnv_ok (CL_FEnv_ofParts env idx base ovl tbls)
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_ofParts_def, CL_strLitStoredBy_def]
QED

Theorem CL_FEnv_ok_pushTable:
  CL_FEnv_ok fe ==> CL_FEnv_ok (CL_FEnv_pushTable fe t)
Proof
  simp [CL_FEnv_ok_def, CL_FEnv_pushTable_def]
QED

(* ---- Lean core functions and the monad FueledM, needed by the untrusted layer only (transcribed by hand from Lean) ---- *)

(* Lean: List.mapM at Except (characteristic equations List.mapM_nil, List.mapM_cons) *)
Definition CL_List_mapM_exc_def:
  CL_List_mapM_exc f [] = CL_Except_ok [] /\
  CL_List_mapM_exc f (a :: as) =
    CL_Except_bind (f a) (\b. CL_Except_bind (CL_List_mapM_exc f as) (\bs. CL_Except_ok (b :: bs)))
End

(* Lean: List.idxOf a l = List.findIdx (· == a) l   (the length if absent) *)
Definition CL_List_idxOf_def:
  CL_List_idxOf a [] = 0 /\
  CL_List_idxOf a (x :: xs) = if x = a then 0 else CL_List_idxOf a xs + 1
End

(* Lean: List.dropLast *)
Definition CL_List_dropLast_def:
  CL_List_dropLast [] = [] /\
  CL_List_dropLast [x] = [] /\
  CL_List_dropLast (x :: y :: ys) = x :: CL_List_dropLast (y :: ys)
End

(* Lean: ConLeche.FueledM α := {p : Nat → CheckM α // ∀ f f' v, f ≤ f' → p f = .ok v → p f' = .ok v}  (Verify/Fueled.lean:31).
   HOL: the function p : num -> (CL_CheckError, α) CL_Except; the subtype's property is the predicate CL_FueledM_ok,
   added as a hypothesis for every quantified FueledM value (data + predicate, as for FEnv). *)
Definition CL_FueledM_ok_def:
  CL_FueledM_ok p <=> !f f' v. f <= f' /\ p f = CL_Except_ok v ==> p f' = CL_Except_ok v
End

(* Lean: instance : Monad FueledM, MonadExceptOf CheckError FueledM  (Verify/Fueled.lean:37-55) *)
Definition CL_FueledM_pure_def:
  CL_FueledM_pure a = \(F:num). CL_Except_ok a
End

Definition CL_FueledM_bind_def:
  CL_FueledM_bind x f = \(F:num). CL_Except_bind (x F) (\a. f a F)
End

Definition CL_FueledM_throw_def:
  CL_FueledM_throw e = \(F:num). CL_Except_error e
End

Theorem CL_FueledM_ok_pure:
  CL_FueledM_ok (CL_FueledM_pure a)
Proof
  simp [CL_FueledM_ok_def, CL_FueledM_pure_def]
QED

Theorem CL_FueledM_ok_throw:
  CL_FueledM_ok (CL_FueledM_throw e)
Proof
  simp [CL_FueledM_ok_def, CL_FueledM_throw_def]
QED

Theorem CL_FueledM_ok_bind:
  CL_FueledM_ok x /\ (!a. CL_FueledM_ok (f a)) ==> CL_FueledM_ok (CL_FueledM_bind x f)
Proof
  rw [CL_FueledM_ok_def, CL_FueledM_bind_def, CL_Except_bind_ok] >> metis_tac []
QED
