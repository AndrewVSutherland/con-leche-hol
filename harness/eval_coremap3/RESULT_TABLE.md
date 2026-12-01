# harness/eval_coremap3: result of the last run

One row per entry and branch of `harness/t3/coremap3.py` (`templates.tsv`). "HOL term": what the generator emits, a<i> = the translation of
the Lean argument at position i. "Lean uses": occurrences of the branch in the elaborated terms of the T3 declarations of
`harness/t3/export.jsonl` (not frozen in T2); a subterm that Lean repeats in an instance argument or a `match` motive is counted each time,
so this is an upper bound of the translated occurrences. "HOL uses": stored definitions/theorems of the 58 `CLT3_*` theories that contain
an instance of the term / number of instances (constants compared by theory and name, types not compared; derived equations are stored
theorems too; `*` = the term has only list/unit constructors, so the count is not specific; `-` = the term is a bare argument).
"prelude": the term is one definition (or constructor) of `CLT3_Prelude` applied to the arguments; `harness/eval_prelude` evaluates
that constant on more cases. Here the same constant is evaluated through the table's term, i.e. with the table's argument order.

| # | probe (Lean constant @ instance) | branch | HOL term | Lean uses | HOL uses | cases | mismatches | prelude |
|---|---|---|---|---|---|---|---|---|
| 1 | `Bind.bind@Option` | monad = Option (function argument: a variable) | `case a4 of NONE => NONE \| SOME v => a5 v` | 44 | 42 / 140 | 240 | 0 |  |
| 2 | `Bind.bind@Option.lam` | monad = Option (function argument: fun y => a5 y) | `case a4 of NONE => NONE \| SOME y => a5 y` | 44 | 42 / 140 | 240 | 0 |  |
| 3 | `Bind.bind@Option.const` | monad = Option (function argument: fun _ => a5 7) | `case a4 of NONE => NONE \| SOME _ => a5 7` | 44 | 42 / 140 | 240 | 0 |  |
| 4 | `Bind.bind@Except` | monad = Except e | `CL_Except_bind a4 a5` | 1 | 6 / 6 | 240 | 0 | yes |
| 5 | `Bind.bind@CheckCM` | monad = CheckCM = StateT s (Except e) | `CL_StateT_bind a4 a5` | 698 | 233 / 1348 | 240 | 0 | yes |
| 6 | `Bind.bind@m` | monad = a monad parameter m (instantiated at CheckCM) | `CL_StateT_bind a4 a5` | 11 | 233 / 1348 | 240 | 0 | yes |
| 7 | `Pure.pure@Option` | monad = Option | `SOME a3` | 18 | 114 / 195 | 8 | 0 |  |
| 8 | `Pure.pure@Except` | monad = Except e | `CL_Except_ok a3` | 3 | 23 / 48 | 8 | 0 | yes |
| 9 | `Pure.pure@CheckCM` | monad = CheckCM | `CL_StateT_pure a3` | 479 | 247 / 1541 | 64 | 0 | yes |
| 10 | `Pure.pure@m` | monad = a monad parameter m | `CL_StateT_pure a3` | 12 | 247 / 1541 | 64 | 0 | yes |
| 11 | `MonadExcept.throw@Except` | monad = Except e | `CL_Except_error a4` | 1 | 18 / 53 | 8 | 0 | yes |
| 12 | `MonadExcept.throw@CheckCM` | monad = CheckCM | `CL_StateT_throw a4` | 195 | 120 / 1203 | 64 | 0 | yes |
| 13 | `MonadExcept.throw@m` | monad = a monad parameter m | `CL_StateT_throw a4` | 15 | 120 / 1203 | 64 | 0 | yes |
| 14 | `MonadState.get` | monad = CheckCM (asserted) | `CL_StateT_get` | 4 | 5 / 5 | 38 | 0 | yes |
| 15 | `MonadState.modifyGet` | monad = CheckCM (asserted) | `CL_StateT_modifyGet a4` | 6 | 8 / 8 | 180 | 0 | yes |
| 16 | `modify` | monad = CheckCM (asserted) | `CL_StateT_modify a3` | 8 | 9 / 9 | 180 | 0 | yes |
| 17 | `Functor.map@Option` | functor = Option (asserted) | `OPTION_MAP a4 a5` | 1 | 26 / 51 | 240 | 0 |  |
| 18 | `guard@Option` | Option (asserted) | `if a2 then SOME () else NONE` | 1 | 1 / 1 | 2 | 0 |  |
| 19 | `Except.ok` | - | `CL_Except_ok a2` | 7 | 23 / 48 | 8 | 0 | yes |
| 20 | `Except.error` | - | `CL_Except_error a2` | 14 | 18 / 53 | 8 | 0 | yes |
| 21 | `Except.isOk` | - | `CL_Except_isOk a2` | 1 | 1 / 2 | 20 | 0 | yes |
| 22 | `Except.map` | - | `CL_Except_map a3 a4` | 1 | 2 / 2 | 160 | 0 | yes |
| 23 | `List.mapM@Option` | monad = Option | `CL_List_mapM_opt a4 a5` | 4 | 5 / 7 | 161 | 0 | yes |
| 24 | `List.mapM@CheckCM` | monad = CheckCM | `CL_List_mapM_st a4 a5` | 2 | 3 / 5 | 161 | 0 | yes |
| 25 | `List.forM@Except` | monad = Except e | `CL_List_forM_exc a3 a4` | 2 | 3 / 5 | 161 | 0 | yes |
| 26 | `List.filterMapM@Option` | monad = Option | `CL_List_filterMapM_opt a4 a5` | 1 | 2 / 4 | 161 | 0 | yes |
| 27 | `Array.foldlM@Except` | monad = Except e (asserted); start = 0, stop = size (asserted) | `CL_List_foldlM_exc a4 a5 a6` | 1 | 2 / 4 | 161 | 0 | yes |
| 28 | `Array.all` | start = 0, stop = size (asserted) | `EVERY a2 a1` | 3 | 27 / 59 | 302 | 0 |  |
| 29 | `Array.foldl` | start = 0, stop = size (asserted) | `FOLDL a2 a3 a4` | 1 | 11 / 15 | 302 | 0 |  |
| 30 | `Array.contains@Nat` | - | `MEM a3 a2` | 4 | 31 / 81 | 224 | 0 |  |
| 31 | `Array.contains@NestKey` | - | `MEM a3 a2` | 4 | 31 / 81 | 540 | 0 |  |
| 32 | `Array.emptyWithCapacity` | - | `[]` | 1 | 385 / 1929* | 6 | 0 |  |
| 33 | `Array.map` | - | `MAP a2 a3` | 2 | 80 / 117 | 181 | 0 |  |
| 34 | `Array.push` | - | `SNOC a2 a1` | 11 | 16 / 28 | 446 | 0 |  |
| 35 | `Array.range` | - | `COUNT_LIST a0` | 1 | 27 / 33 | 46 | 0 |  |
| 36 | `Array.replicate` | - | `REPLICATE a1 a2` | 1 | 2 / 2 | 66 | 0 |  |
| 37 | `Array.set!` | - | `LUPDATE a3 a2 a1` | 1 | 2 / 3 | 1244 | 0 |  |
| 38 | `Array.toList` | - | `a1` | 8 | - | 223 | 0 |  |
| 39 | `List.toArray` | - | `a1` | 24 | - | 223 | 0 |  |
| 40 | `GetElem.getElem@Array` | instance = Array.instGetElemNatLtSize | `EL a6 a5` | 7 | 9 / 25 | 1083 | 0 |  |
| 41 | `GetElem.getElem@List` | instance = List.instGetElemNatLtLength | `EL a6 a5` | 1 | 9 / 25 | 1083 | 0 |  |
| 42 | `Bool.not` | - | `~a0` | 111 | 80 / 290 | 2 | 0 |  |
| 43 | `Char.ofNat` | - | `CL_Char_ofNat a0` | 4 | 21 / 1012 | 1168 | 0 |  |
| 44 | `Char.toString` | - | `[a0]` | 2 | 244 / 1511* | 620 | 0 |  |
| 45 | `Char.toUpper` | - | `\x. CL_Char_toUpper x` | 1 | 1 / 1 | 620 | 0 | yes |
| 46 | `Char.val` | - | `(n2w (CL_Char_toNat a0) : word32)` | 2 | 2 / 2 | 620 | 0 |  |
| 47 | `UInt32.toNat` | - | `w2n a0` | 1 | 2 / 2 | 324 | 0 |  |
| 48 | `Lean.isIdFirst` | - | `CL_Lean_isIdFirst a0` | 1 | 2 / 2 | 620 | 0 | yes |
| 49 | `Lean.isIdRest` | - | `\x. CL_Lean_isIdRest x` | 1 | 1 / 1 | 620 | 0 | yes |
| 50 | `List.any` | - | `EXISTS a2 a1` | 14 | 8 / 9 | 302 | 0 |  |
| 51 | `List.eraseDups@Nat` | - | `CL_List_eraseDups a2` | 1 | 2 / 2 | 181 | 0 | yes |
| 52 | `List.eraseDups@Name` | - | `CL_List_eraseDups a2` | 1 | 2 / 2 | 100 | 0 | yes |
| 53 | `List.filter` | - | `FILTER a1 a2` | 14 | 11 / 12 | 302 | 0 |  |
| 54 | `List.filterMap` | - | `CL_List_filterMap a2 a3` | 6 | 7 / 10 | 161 | 0 | yes |
| 55 | `List.findIdx?` | - | `CL_List_findIdxQ a1 a2` | 7 | 8 / 8 | 161 | 0 | yes |
| 56 | `List.findSome?` | - | `CL_List_findSomeQ a2 a3` | 1 | 2 / 4 | 161 | 0 | yes |
| 57 | `List.flatMap` | - | `FLAT (MAP a2 a3)` | 2 | 3 / 3 | 302 | 0 |  |
| 58 | `List.flatten` | - | `FLAT a1` | 1 | 3 / 3 | 381 | 0 |  |
| 59 | `List.getLast?` | - | `CL_List_getLastQ a1` | 3 | 4 / 7 | 223 | 0 | yes |
| 60 | `List.head?` | - | `CL_List_headQ a1` | 9 | 10 / 11 | 223 | 0 | yes |
| 61 | `List.headD` | - | `CL_List_headD a1 a2` | 1 | 2 / 3 | 223 | 0 | yes |
| 62 | `List.mapIdx` | - | `MAPi a2 a3` | 5 | 4 / 5 | 302 | 0 |  |
| 63 | `List.replicate@Nat` | - | `REPLICATE a1 a2` | 1 | 2 / 2 | 66 | 0 |  |
| 64 | `List.replicate@Char` | - | `REPLICATE a1 a2` | 1 | 2 / 2 | 40 | 0 |  |
| 65 | `List.sum@Nat` | type = Nat (asserted) | `SUM a3` | 2 | 1 / 1 | 223 | 0 |  |
| 66 | `List.zipIdx` | - | `CL_List_zipIdx a1 a2` | 2 | 3 / 5 | 446 | 0 | yes |
| 67 | `Option.bind` | function argument: a variable | `case a2 of NONE => NONE \| SOME v => a3 v` | 3 | 42 / 140 | 240 | 0 |  |
| 68 | `Option.bind.lam` | function argument: fun y => a3 y | `case a2 of NONE => NONE \| SOME y => a3 y` | 3 | 42 / 140 | 240 | 0 |  |
| 69 | `Option.bind.const` | function argument: fun _ => a3 7 | `case a2 of NONE => NONE \| SOME _ => a3 7` | 3 | 42 / 140 | 240 | 0 |  |
| 70 | `Option.getD` | - | `CL_Option_getD a1 a2` | 14 | 13 / 14 | 32 | 0 |  |
| 71 | `Option.isNone` | - | `IS_NONE a1` | 11 | 6 / 6 | 8 | 0 |  |
| 72 | `Std.HashMap.getD@Nat` | - | `CL_HashMap_getD a4 a5 a6` | 2 | 3 / 3 | 489 | 0 | yes |
| 73 | `Std.HashMap.getD@Name` | - | `CL_HashMap_getD a4 a5 a6` | 2 | 3 / 3 | 150 | 0 | yes |
| 74 | `Std.HashMap.isEmpty@Nat` | - | `a4 = FEMPTY` | 2 | 3 / 3 | 49 | 0 |  |
| 75 | `Std.HashMap.isEmpty@Name` | - | `a4 = FEMPTY` | 2 | 3 / 3 | 49 | 0 |  |
| 76 | `Std.HashMap.size@Nat` | - | `CARD (FDOM a4)` | 3 | 2 / 2 | 253 | 0 |  |
| 77 | `Std.HashMap.size@Name` | - | `CARD (FDOM a4)` | 3 | 2 / 2 | 199 | 0 |  |
| 78 | `Std.HashMap.size@ExprListNat` | - | `CARD (FDOM a4)` | 3 | 2 / 2 | 199 | 0 |  |
| 79 | `Std.HashSet.contains@Nat` | - | `a4 IN FDOM a3` | 4 | 3 / 13 | 489 | 0 |  |
| 80 | `Std.HashSet.contains@Name` | - | `a4 IN FDOM a3` | 4 | 3 / 13 | 686 | 0 |  |
| 81 | `Std.HashSet.contains@Expr` | - | `a4 IN FDOM a3` | 4 | 3 / 13 | 730 | 0 |  |
| 82 | `Std.HashSet.insert@Nat` | - | `a3 \|+ (a4, ())` | 2 | 5 / 15 | 441 | 0 |  |
| 83 | `Std.HashSet.insert@Name` | - | `a3 \|+ (a4, ())` | 2 | 5 / 15 | 429 | 0 |  |
| 84 | `Std.HashSet.insert@Expr` | - | `a3 \|+ (a4, ())` | 2 | 5 / 15 | 528 | 0 |  |
| 85 | `EmptyCollection.emptyCollection@HashMap` | instance = Std.HashMap.instEmptyCollection | `FEMPTY` | 59 | 21 / 64 | 1 | 0 |  |
| 86 | `EmptyCollection.emptyCollection@HashSet` | instance = Std.HashSet.instEmptyCollection | `FEMPTY` | 5 | 21 / 64 | 1 | 0 |  |
| 87 | `String.foldl` | - | `FOLDL a1 a2 a3` | 2 | 11 / 15 | 300 | 0 |  |
| 88 | `String.intercalate` | - | `CL_String_intercalate a0 a1` | 1 | 2 / 3 | 348 | 0 | yes |
| 89 | `String.length` | - | `LENGTH a0` | 5 | 96 / 290 | 1773 | 0 |  |
| 90 | `String.ofList` | - | `a0` | 1 | - | 826 | 0 |  |
| 91 | `String.startsWith` | pattern type = String (asserted) | `a2 <<= a1` | 2 | 2 / 2 | 2500 | 0 |  |
| 92 | `Sum.inl` | - | `INL a2` | 1 | 4 / 31 | 30 | 0 |  |
| 93 | `Sum.inr` | - | `INR a2` | 1 | 4 / 51 | 24 | 0 |  |
| 94 | `ToString.toString@Nat` | instance = instToStringNat | `CL_Nat_repr a2` | 20 | 15 / 28 | 302 | 0 | yes |
| 95 | `ToString.toString@String` | instance = instToStringString | `I a2` | 225 | 70 / 483 | 50 | 0 |  |
| 96 | `ToString.toString@Bool` | instance = instToStringBool | `CL_Bool_toString a2` | 1 | 2 / 2 | 2 | 0 | yes |
| 97 | `ToString.toString@Name` | instance = ConLeche.Name.instToString (a project instance: its generated definition) | `CL_Name_render a2` | 121 | 44 / 152 | 1328 | 0 |  |
| 98 | `ToString.toString@ListName` | instance = instToStringList (of Name.instToString) | `CL_List_toString CL_Name_render a2` | 4 | 1 / 4 | 81 | 0 |  |
| 99 | `Nat.toDigits` | - | `CL_Nat_toDigits a0 a1` | 1 | 3 / 3 | 245 | 0 | yes |
| 100 | `Nat.log2` | - | `CL_Nat_log2 a0` | 1 | 2 / 3 | 262 | 0 | yes |
| 101 | `PUnit.unit` | - | `()` | 0 | 90 / 277* | 1 | 0 |  |
| 102 | `HAppend.hAppend@List` | type = List | `a4 ++ a5` | 39 | 77 / 359 | 229 | 0 |  |
| 103 | `HAppend.hAppend@Array` | type = Array (Array ++ Array) | `a4 ++ a5` | 1 | 77 / 359 | 229 | 0 |  |
| 104 | `HAppend.hAppend@ArrayList` | type = Array (Array ++ List: Array.instHAppendList) | `a4 ++ a5` | 2 | 77 / 359 | 229 | 0 |  |
| 105 | `HAppend.hAppend@String` | type = String | `a4 ++ a5` | 255 | 77 / 359 | 961 | 0 |  |
| 106 | `LE.le@Nat` | type = Nat | `a2 <= a3` | 81 | 44 / 85 | 576 | 0 |  |
| 107 | `LT.lt@Nat` | type = Nat | `a2 < a3` | 115 | 65 / 140 | 576 | 0 |  |
| 108 | `LE.le@Int` | type = Int | `a2 <= a3` | 0 | 0 / 0 | 441 | 0 |  |
| 109 | `LT.lt@Int` | type = Int | `a2 < a3` | 0 | 0 / 0 | 441 | 0 |  |
| 110 | `LE.le@UInt32` | type = UInt32 | `word_ls a2 a3` | 24 | 1 / 24 | 576 | 0 |  |
| 111 | `LT.lt@UInt32` | type = UInt32 | `word_lo a2 a3` | 1 | 1 / 1 | 576 | 0 |  |
| 112 | `LE.le@UInt64` | type = UInt64 | `word_ls a2 a3` | 0 | 1 / 24 | 196 | 0 |  |
| 113 | `LT.lt@UInt64` | type = UInt64 | `word_lo a2 a3` | 0 | 1 / 1 | 196 | 0 |  |
| | **total** | | | | | **36472** | **0** | |

113 rows over the 74 Lean constants of the table; 40 rows are a single `CLT3_Prelude` definition (also evaluated by `harness/eval_prelude`).

Branches of the table without a row (not evaluated): `Bind.bind` / `Pure.pure` / `MonadExcept.throw` at the monads `fueled` and `pair`
(`CL_FueledM_*`, `CL_PairM_*`) and `List.mapM` at `Except` (`CL_List_mapM_exc`). These HOL constants are defined in `harness/t3/lemmas/`
(the untrusted layer), not in `trusted_t2`/`trusted_t3`; `coremap3.monad` returns `fueled`/`pair` only through a generator with a `monad_of` method, and
`mktemplates.py` checks that every occurrence of every entry in the T3 declarations of `export.jsonl` falls under the branch of a row above.
