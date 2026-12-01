Theory CLT_Prelude
Ancestors list option arithmetic words integer finite_map gcd string
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: Char  Init/Prelude.lean:2979-2984 ; Nat.isValidChar  Init/Prelude.lean:2986-2994 *)
val CL_Char_TY_DEF = new_type_definition ("CL_Char",
  prove (“?n:num. (\n. n < 55296 \/ 57343 < n /\ n < 1114112) n”, qexists_tac ‘0’ >> simp []));

(* Lean: Char.toNat  Init/Data/Char/Basic.lean ; Char.ofNatAux  Init/Prelude.lean:3010-3015 *)
val CL_Char_bij = define_new_type_bijections
  {name = "CL_Char_bij", ABS = "CL_Char_ofNatAux", REP = "CL_Char_toNat", tyax = CL_Char_TY_DEF};

(* Lean: Char.ofNat  Init/Prelude.lean:3022-3025 *)
Definition CL_Char_ofNat_def:
  CL_Char_ofNat n = if n < 55296 \/ 57343 < n /\ n < 1114112 then CL_Char_ofNatAux n else CL_Char_ofNatAux 0
End

(* Lean: String  Init/Prelude.lean ; String.toList  Init/Data/String/Basic.lean:243-244 *)
Type CL_String = “:CL_Char list”

(* Lean: string literals "..." (ASCII) *)
Definition CL_Str_def:
  CL_Str (s : string) = MAP (\c. CL_Char_ofNat (ORD c)) s
End

(* Lean: mixHash  Init/Prelude.lean:4827-4829 *)
val _ = new_constant ("CL_mixHash", “:word64 -> word64 -> word64”);

(* Lean: String.hash  Init/Prelude.lean:4836-4838 *)
val _ = new_constant ("CL_String_hash", “:CL_String -> word64”);

(* Lean: maxOfLe  Init/Prelude.lean:1441-1442 ; instMaxUInt64 *)
Definition CL_UInt64_max_def:
  CL_UInt64_max (x : word64) (y : word64) = if word_ls x y then y else x
End

(* Lean: Option.getD  Init/Prelude.lean:3085-3088 *)
Definition CL_Option_getD_def:
  CL_Option_getD opt dflt =
    case opt of
      SOME x => x
    | NONE => dflt
End

(* Lean: List.getD  Init/Data/List/BasicAux.lean:43-44 *)
Definition CL_List_getD_def:
  CL_List_getD as (i:num) fallback = CL_Option_getD (oEL i as) fallback
End

(* Lean: Nat.bitwise  Init/Data/Nat/Bitwise/Basic.lean:27-42 *)
Definition CL_Nat_bitwise_def:
  CL_Nat_bitwise (f : bool -> bool -> bool) (n:num) (m:num) =
    if n = 0 then
      (if f F T then m else 0)
    else if m = 0 then
      (if f T F then n else 0)
    else
      let n' = n DIV 2 in
      let m' = m DIV 2 in
      let b1 = (n MOD 2 = 1) in
      let b2 = (m MOD 2 = 1) in
      let r = CL_Nat_bitwise f n' m' in
      if f b1 b2 then r + r + 1 else r + r
Termination
  WF_REL_TAC ‘measure (\(f, n, m). n)’ >> rw []
End

(* Lean: Nat.land  Init/Data/Nat/Bitwise/Basic.lean:50 *)
Definition CL_Nat_land_def:
  CL_Nat_land = CL_Nat_bitwise (\a b. a /\ b)
End

(* Lean: Nat.lor  Init/Data/Nat/Bitwise/Basic.lean:58 *)
Definition CL_Nat_lor_def:
  CL_Nat_lor = CL_Nat_bitwise (\a b. a \/ b)
End

(* Lean: Nat.xor  Init/Data/Nat/Bitwise/Basic.lean:66 *)
Definition CL_Nat_xor_def:
  CL_Nat_xor = CL_Nat_bitwise (\a b. a <> b)
End

(* Lean: Nat.shiftLeft  Init/Data/Nat/Bitwise/Basic.lean:79-81 *)
Definition CL_Nat_shiftLeft_def:
  CL_Nat_shiftLeft n 0 = n /\
  CL_Nat_shiftLeft n (SUC m) = CL_Nat_shiftLeft (2 * n) m
End

(* Lean: Nat.shiftRight  Init/Data/Nat/Bitwise/Basic.lean:95-97 *)
Definition CL_Nat_shiftRight_def:
  CL_Nat_shiftRight n 0 = n /\
  CL_Nat_shiftRight n (SUC m) = CL_Nat_shiftRight n m DIV 2
End
