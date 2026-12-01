Theory CLT3_Kernel_Name
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Display.Acc  ConLeche/Kernel/Name.lean:162-168 *)
Datatype:
  CL_Display_Acc = <|
    out : CL_String ;
    len : num ;
    dropped : num ;
    full : bool
  |>
End

(* Lean: ConLeche.Display.maxLen  ConLeche/Kernel/Name.lean:154-155 *)
Definition CL_Display_maxLen_def:
  CL_Display_maxLen = 512
End

(* Lean: ConLeche.Display.Acc.piece  ConLeche/Kernel/Name.lean:170-175 *)
Definition CL_Display_Acc_piece_def:
  CL_Display_Acc_piece a p raw =
    if a.full \/ a.len + LENGTH p > CL_Display_maxLen then
      <| out := a.out ; len := a.len ; dropped := (a.dropped + raw) ; full := T |>
    else
      <| out := (a.out ++ p) ; len := (a.len + LENGTH p) ; dropped := a.dropped ; full := a.full |>
End

(* Lean: ConLeche.Display.Acc.chars  ConLeche/Kernel/Name.lean:177-179 *)
Definition CL_Display_Acc_chars_def:
  CL_Display_Acc_chars a s = FOLDL (\a1 c. CL_Display_Acc_piece a1 [c] 1) a s
End

(* Lean: ConLeche.Display.codeEscape  ConLeche/Kernel/Name.lean:157-160 *)
Definition CL_Display_codeEscape_def:
  CL_Display_codeEscape c =
    let ds = MAP (\x. CL_Char_toUpper x) (CL_Nat_toDigits 16 (w2n (n2w (CL_Char_toNat c) : word32))) in
    [CL_Char_ofNat 92; CL_Char_ofNat 117; CL_Char_ofNat 123] ++
      (REPLICATE (4 - LENGTH ds) (CL_Char_ofNat 48) ++ ds) ++
      CL_Str "}"
End

(* Lean: ConLeche.Display.unsafeChar  ConLeche/Kernel/Name.lean:136-152 *)
Definition CL_Display_unsafeChar_def:
  CL_Display_unsafeChar c <=>
    let v = (n2w (CL_Char_toNat c) : word32) in
    (((((((((((((((((((((((word_lo v 32w \/ word_ls 127w v /\ word_ls v 160w) \/ v = 173w) \/
                         word_ls 1536w v /\ word_ls v 1541w) \/
                        v = 1564w) \/
                       v = 1757w) \/
                      v = 1807w) \/
                     word_ls 2192w v /\ word_ls v 2193w) \/
                    v = 2274w) \/
                   v = 5760w) \/
                  v = 6158w) \/
                 word_ls 8192w v /\ word_ls v 8207w) \/
                word_ls 8232w v /\ word_ls v 8239w) \/
               word_ls 8287w v /\ word_ls v 8292w) \/
              word_ls 8294w v /\ word_ls v 8303w) \/
             v = 12288w) \/
            v = 65279w) \/
           word_ls 65529w v /\ word_ls v 65531w) \/
          v = 69821w) \/
         v = 69837w) \/
        word_ls 78896w v /\ word_ls v 78911w) \/
       word_ls 113824w v /\ word_ls v 113827w) \/
      word_ls 119155w v /\ word_ls v 119162w) \/
     v = 917505w) \/
    word_ls 917536w v /\ word_ls v 917631w
End

(* Lean: ConLeche.Display.Acc.escaped  ConLeche/Kernel/Name.lean:181-187 *)
Definition CL_Display_Acc_escaped_def:
  CL_Display_Acc_escaped a close s =
    FOLDL
      (\a1 c.
         if c = CL_Char_ofNat 92 then
           CL_Display_Acc_piece a1 [CL_Char_ofNat 92; CL_Char_ofNat 92] 1
         else if c = close \/ CL_Display_unsafeChar c then
           CL_Display_Acc_piece a1 (CL_Display_codeEscape c) 1
         else
           CL_Display_Acc_piece a1 [c] 1)
      a
      s
End

(* Lean: ConLeche.Display.idShaped  ConLeche/Kernel/Name.lean:193-200 *)
Definition CL_Display_idShaped_def:
  CL_Display_idShaped s <=>
    case s of [] => F | c :: cs => CL_Lean_isIdFirst c /\ EVERY (\x. CL_Lean_isIdRest x) cs
End

(* Lean: ConLeche.Display.Acc.component  ConLeche/Kernel/Name.lean:202-207 *)
Definition CL_Display_Acc_component_def:
  CL_Display_Acc_component a s =
    if CL_Display_idShaped s then
      CL_Display_Acc_chars a s
    else
      CL_Display_Acc_piece
        (CL_Display_Acc_escaped (CL_Display_Acc_piece a [CL_Char_ofNat 171] 0) (CL_Char_ofNat 187) s)
        [CL_Char_ofNat 187]
        0
End

(* Lean: ConLeche.Display.Acc.finish  ConLeche/Kernel/Name.lean:189-191 *)
Definition CL_Display_Acc_finish_def:
  CL_Display_Acc_finish a =
    if a.full then
      a.out ++
        (I [CL_Char_ofNat 8230; CL_Char_ofNat 91] ++ CL_Nat_repr a.dropped ++
           I (CL_Str " more characters]"))
    else
      a.out
End

(* Lean: ConLeche.Name.componentList  ConLeche/Kernel/Name.lean:223-228 *)
Definition CL_Name_componentList_def:
  CL_Name_componentList CL_Name_anonymous acc = acc /\
  CL_Name_componentList (CL_Name_str p s) acc = CL_Name_componentList p (INL s :: acc) /\
  CL_Name_componentList (CL_Name_num p n) acc = CL_Name_componentList p (INR n :: acc)
End

(* Lean: ConLeche.Name.render  ConLeche/Kernel/Name.lean:230-246 *)
Definition CL_Name_render_def:
  CL_Name_render CL_Name_anonymous = CL_Str "[anonymous]" /\
  CL_Name_render n =
    (let (a, _) = FOLDL
             (\x c.
                let (a, first) = x in
                let a1 = (if first then a else CL_Display_Acc_piece a (CL_Str ".") 1) in
                case c of
                  INL s => (CL_Display_Acc_component a1 s, F)
                | INR k => (CL_Display_Acc_chars a1 (CL_Nat_repr k), F))
             (<| out := CL_Str "" ; len := 0 ; dropped := 0 ; full := F |>, T)
             (CL_Name_componentList n []) in
     CL_Display_Acc_finish a)
End

(* Lean: ConLeche.instInhabitedName  ConLeche/Kernel/Name.lean:39-39 *)
Definition CL_instInhabitedName_def:
  CL_instInhabitedName = CL_Name_anonymous
End
