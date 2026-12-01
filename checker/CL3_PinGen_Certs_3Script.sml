Theory CL3_PinGen_Certs_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_PinGen_Certs_1 CL3_PinGen_Certs_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.bitwiseUnfold  PinGen_Certs.lean:353 *)
Theorem CL_PinGen_bitwiseUnfold:
  !(f:bool -> bool -> bool) (x:num) (y:num). CL_Nat_bitwise f x y = (if x = 0 then (if f F T then y else 0) else if y = 0 then (if f T F then x else 0) else (if f (x MOD 2 = 1) (y MOD 2 = 1) then CL_Nat_bitwise f (x DIV 2) (y DIV 2) + CL_Nat_bitwise f (x DIV 2) (y DIV 2) + 1 else CL_Nat_bitwise f (x DIV 2) (y DIV 2) + CL_Nat_bitwise f (x DIV 2) (y DIV 2)))
Proof
  simp [Once CL_Nat_bitwise_def, LET_THM]
QED

(* Lean: ConLeche.PinGen.bitwiseStep  PinGen_Certs.lean:381 *)
Theorem CL_PinGen_bitwiseStep:
  !(f:bool -> bool -> bool) (x:num) (y:num). x <> 0 ==> y <> 0 ==> CL_Nat_bitwise f x y = (if f (x MOD 2 = 1) (y MOD 2 = 1) then CL_Nat_bitwise f (x DIV 2) (y DIV 2) + CL_Nat_bitwise f (x DIV 2) (y DIV 2) + 1 else CL_Nat_bitwise f (x DIV 2) (y DIV 2) + CL_Nat_bitwise f (x DIV 2) (y DIV 2))
Proof
  simp [Once CL_PinGen_bitwiseUnfold]
QED

(* Lean: ConLeche.PinGen.bitwiseZeroLeft  PinGen_Certs.lean:389 *)
Theorem CL_PinGen_bitwiseZeroLeft:
  !(f:bool -> bool -> bool) (y:num). CL_Nat_bitwise f 0 y = (if f F T then y else 0)
Proof
  simp [Once CL_PinGen_bitwiseUnfold]
QED

(* Lean: ConLeche.PinGen.bitwiseZeroRight  PinGen_Certs.lean:393 *)
Theorem CL_PinGen_bitwiseZeroRight:
  !(f:bool -> bool -> bool) (x:num). x <> 0 ==> CL_Nat_bitwise f x 0 = (if f T F then x else 0)
Proof
  simp [Once CL_PinGen_bitwiseUnfold]
QED
