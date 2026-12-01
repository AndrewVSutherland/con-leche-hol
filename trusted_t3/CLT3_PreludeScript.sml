Theory CLT3_Prelude
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: Except  Init/Prelude.lean *)
Datatype:
  CL_Except = CL_Except_error 'a | CL_Except_ok 'b
End

(* Lean: Except.bind, Except.instMonad  Init/Prelude.lean *)
Definition CL_Except_bind_def:
  CL_Except_bind ma f =
    case ma of
      CL_Except_error err => CL_Except_error err
    | CL_Except_ok v => f v
End

(* Lean: Except.map  Init/Prelude.lean *)
Definition CL_Except_map_def:
  CL_Except_map f ma =
    case ma of
      CL_Except_error err => CL_Except_error err
    | CL_Except_ok v => CL_Except_ok (f v)
End

(* Lean: Except.isOk  Init/Control/Except.lean *)
Definition CL_Except_isOk_def:
  (CL_Except_isOk (CL_Except_ok a) <=> T) /\
  (CL_Except_isOk (CL_Except_error e) <=> F)
End

(* Lean: StateT σ m α := σ → m (α × σ), StateT.bind, with m = Except ε  Init/Prelude.lean *)
Definition CL_StateT_bind_def:
  CL_StateT_bind x f = \s. CL_Except_bind (x s) (\(a, s'). f a s')
End

(* Lean: StateT.pure *)
Definition CL_StateT_pure_def:
  CL_StateT_pure a = \s. CL_Except_ok (a, s)
End

(* Lean: StateT.instMonadExceptOf (throw := StateT.lift ∘ throw), StateT.lift *)
Definition CL_StateT_throw_def:
  CL_StateT_throw e = \s. CL_Except_bind (CL_Except_error e) (\a. CL_Except_ok (a, s))
End

(* Lean: StateT.get *)
Definition CL_StateT_get_def:
  CL_StateT_get = \s. CL_Except_ok (s, s)
End

(* Lean: StateT.modifyGet *)
Definition CL_StateT_modifyGet_def:
  CL_StateT_modifyGet f = \s. CL_Except_ok (f s)
End

(* Lean: modify f := modifyGet fun s => (PUnit.unit, f s) *)
Definition CL_StateT_modify_def:
  CL_StateT_modify f = CL_StateT_modifyGet (\s. ((), f s))
End

(* Lean: List.mapM (Init/Data/List/Control.lean), at Option; characteristic equations List.mapM_nil, List.mapM_cons *)
Definition CL_List_mapM_opt_def:
  CL_List_mapM_opt f [] = SOME [] /\
  CL_List_mapM_opt f (a :: as) =
    (case f a of NONE => NONE | SOME b => (case CL_List_mapM_opt f as of NONE => NONE | SOME bs => SOME (b :: bs)))
End

(* Lean: List.mapM at StateT σ (Except ε) *)
Definition CL_List_mapM_st_def:
  CL_List_mapM_st f [] = CL_StateT_pure [] /\
  CL_List_mapM_st f (a :: as) =
    CL_StateT_bind (f a) (\b. CL_StateT_bind (CL_List_mapM_st f as) (\bs. CL_StateT_pure (b :: bs)))
End

(* Lean: List.forM at Except ε *)
Definition CL_List_forM_exc_def:
  CL_List_forM_exc [] f = CL_Except_ok () /\
  CL_List_forM_exc (a :: as) f = CL_Except_bind (f a) (\u. CL_List_forM_exc as f)
End

(* Lean: List.filterMapM at Option (loop with a reversed accumulator: in-order results) *)
Definition CL_List_filterMapM_opt_def:
  CL_List_filterMapM_opt f [] = SOME [] /\
  CL_List_filterMapM_opt f (a :: as) =
    (case f a of
       NONE => NONE
     | SOME ob =>
         (case CL_List_filterMapM_opt f as of
            NONE => NONE
          | SOME bs => SOME (case ob of NONE => bs | SOME b => b :: bs)))
End

(* Lean: Array.foldlM at Except ε (start 0, stop size): left to right *)
Definition CL_List_foldlM_exc_def:
  CL_List_foldlM_exc f init [] = CL_Except_ok init /\
  CL_List_foldlM_exc f init (a :: as) = CL_Except_bind (f init a) (\b. CL_List_foldlM_exc f b as)
End

(* Lean: List.filterMap  Init/Data/List/Basic.lean *)
Definition CL_List_filterMap_def:
  CL_List_filterMap f [] = [] /\
  CL_List_filterMap f (a :: as) =
    case f a of
      NONE => CL_List_filterMap f as
    | SOME b => b :: CL_List_filterMap f as
End

(* Lean: List.findSome?  Init/Data/List/Basic.lean *)
Definition CL_List_findSomeQ_def:
  CL_List_findSomeQ f [] = NONE /\
  CL_List_findSomeQ f (a :: as) =
    case f a of
      SOME b => SOME b
    | NONE => CL_List_findSomeQ f as
End

(* Lean: List.findIdx?  Init/Data/List/Basic.lean (go l 0) *)
Definition CL_List_findIdxQ_go_def:
  CL_List_findIdxQ_go p [] (i:num) = NONE /\
  CL_List_findIdxQ_go p (a :: as) i = if p a then SOME i else CL_List_findIdxQ_go p as (i + 1)
End

Definition CL_List_findIdxQ_def:
  CL_List_findIdxQ p l = CL_List_findIdxQ_go p l 0
End

(* Lean: List.getLast?  Init/Data/List/Basic.lean *)
Definition CL_List_getLastQ_def:
  CL_List_getLastQ [] = NONE /\
  CL_List_getLastQ (a :: as) = SOME (LAST (a :: as))
End

(* Lean: List.head?, List.headD *)
Definition CL_List_headQ_def:
  CL_List_headQ [] = NONE /\
  CL_List_headQ (a :: as) = SOME a
End

Definition CL_List_headD_def:
  CL_List_headD [] d = d /\
  CL_List_headD (a :: as) d = a
End

(* Lean: List.zipIdx  Init/Data/List/Basic.lean *)
Definition CL_List_zipIdx_def:
  CL_List_zipIdx [] (n:num) = [] /\
  CL_List_zipIdx (a :: as) n = (a, n) :: CL_List_zipIdx as (n + 1)
End

(* Lean: List.eraseDups = eraseDupsBy (· == ·), loop keeps the first occurrence  Init/Data/List/Basic.lean *)
Definition CL_List_eraseDups_loop_def:
  CL_List_eraseDups_loop [] bs = REVERSE bs /\
  CL_List_eraseDups_loop (a :: as) bs =
    if MEM a bs then CL_List_eraseDups_loop as bs else CL_List_eraseDups_loop as (a :: bs)
End

Definition CL_List_eraseDups_def:
  CL_List_eraseDups l = CL_List_eraseDups_loop l []
End

(* Lean: Std.HashMap.getD *)
Definition CL_HashMap_getD_def:
  CL_HashMap_getD m k fallback = CL_Option_getD (FLOOKUP m k) fallback
End

(* Lean: Nat.log2  Init/Data/Nat/Log2.lean *)
Definition CL_Nat_log2_def:
  CL_Nat_log2 (n:num) = if n >= 2 then CL_Nat_log2 (n DIV 2) + 1 else 0
End

(* Lean: Nat.digitChar  Init/Data/Repr.lean:180-198 *)
Definition CL_Nat_digitChar_def:
  CL_Nat_digitChar (n:num) =
    if n < 10 then CL_Char_ofNat (48 + n)
    else if n < 16 then CL_Char_ofNat (87 + n)
    else CL_Char_ofNat 42
End

(* Lean: Nat.toDigitsCore  Init/Data/Repr.lean:199-205 *)
Definition CL_Nat_toDigitsCore_def:
  CL_Nat_toDigitsCore (base:num) 0 (n:num) ds = ds /\
  CL_Nat_toDigitsCore base (SUC fuel) n ds =
    (let d = CL_Nat_digitChar (n MOD base) in
     let n' = n DIV base in
     if n' = 0 then d :: ds else CL_Nat_toDigitsCore base fuel n' (d :: ds))
End

(* Lean: Nat.toDigits  Init/Data/Repr.lean:217-218 *)
Definition CL_Nat_toDigits_def:
  CL_Nat_toDigits base n = CL_Nat_toDigitsCore base (n + 1) n []
End

(* Lean: Nat.repr (instToStringNat)  Init/Data/Repr.lean:247-248 *)
Definition CL_Nat_repr_def:
  CL_Nat_repr n = CL_Nat_toDigits 10 n
End

(* Lean: instToStringBool *)
Definition CL_Bool_toString_def:
  CL_Bool_toString b = if b then CL_Str "true" else CL_Str "false"
End

(* Lean: String.intercalate  Init/Data/String/Basic.lean *)
Definition CL_String_intercalate_go_def:
  CL_String_intercalate_go (acc : CL_String) (s : CL_String) [] = acc /\
  CL_String_intercalate_go acc s (a :: as) = CL_String_intercalate_go (acc ++ s ++ a) s as
End

Definition CL_String_intercalate_def:
  CL_String_intercalate (s : CL_String) [] = [] /\
  CL_String_intercalate s (a :: as) = CL_String_intercalate_go a s as
End

(* Lean: List.toString (instToStringList): "[]" or "[a, b, c]" *)
Definition CL_List_toString_def:
  CL_List_toString f [] = CL_Str "[]" /\
  CL_List_toString f (a :: as) =
    CL_Str "[" ++ FOLDL (\r b. r ++ CL_Str ", " ++ f b) (f a) as ++ CL_Str "]"
End

(* Lean: Char.isUpper, Char.isLower, Char.isAlpha, Char.isDigit, Char.isAlphanum  Init/Data/Char/Basic.lean *)
Definition CL_Char_isAlpha_def:
  CL_Char_isAlpha c <=>
    (65 <= CL_Char_toNat c /\ CL_Char_toNat c <= 90) \/ (97 <= CL_Char_toNat c /\ CL_Char_toNat c <= 122)
End

Definition CL_Char_isAlphanum_def:
  CL_Char_isAlphanum c <=> CL_Char_isAlpha c \/ (48 <= CL_Char_toNat c /\ CL_Char_toNat c <= 57)
End

(* Lean: Char.toUpper  Init/Data/Char/Basic.lean *)
Definition CL_Char_toUpper_def:
  CL_Char_toUpper c =
    if 97 <= CL_Char_toNat c /\ CL_Char_toNat c <= 122 then CL_Char_ofNat (CL_Char_toNat c - 32) else c
End

(* Lean: Lean.isLetterLike  Init/Meta/Defs.lean:101-109 *)
Definition CL_Lean_isLetterLike_def:
  CL_Lean_isLetterLike c <=>
    let v = CL_Char_toNat c in
      (0x3b1 <= v /\ v <= 0x3c9 /\ v <> 0x3bb) \/
      (0x391 <= v /\ v <= 0x3A9 /\ v <> 0x3A0 /\ v <> 0x3A3) \/
      (0x3ca <= v /\ v <= 0x3fb) \/
      (0x1f00 <= v /\ v <= 0x1ffe) \/
      (0x2100 <= v /\ v <= 0x214f) \/
      (0x1d49c <= v /\ v <= 0x1d59f) \/
      (0x00c0 <= v /\ v <= 0x00ff /\ v <> 0x00d7 /\ v <> 0x00f7) \/
      (0x0100 <= v /\ v <= 0x017f)
End

(* Lean: Lean.isSubScriptAlnum, Lean.isNumericSubscript  Init/Meta/Defs.lean:111-118 *)
Definition CL_Lean_isSubScriptAlnum_def:
  CL_Lean_isSubScriptAlnum c <=>
    let v = CL_Char_toNat c in
      (0x2080 <= v /\ v <= 0x2089) \/ (0x2090 <= v /\ v <= 0x209c) \/ (0x1d62 <= v /\ v <= 0x1d6a) \/ v = 0x2c7c
End

(* Lean: Lean.isIdFirst  Init/Meta/Defs.lean:120-121 *)
Definition CL_Lean_isIdFirst_def:
  CL_Lean_isIdFirst c <=> CL_Char_isAlpha c \/ CL_Char_toNat c = 95 \/ CL_Lean_isLetterLike c
End

(* Lean: Lean.isIdRest  Init/Meta/Defs.lean:133-134 *)
Definition CL_Lean_isIdRest_def:
  CL_Lean_isIdRest c <=>
    CL_Char_isAlphanum c \/ CL_Char_toNat c = 95 \/ CL_Char_toNat c = 39 \/ CL_Char_toNat c = 33 \/
    CL_Char_toNat c = 63 \/ CL_Lean_isLetterLike c \/ CL_Lean_isSubScriptAlnum c
End
