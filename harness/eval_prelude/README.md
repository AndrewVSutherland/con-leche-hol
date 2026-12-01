# harness/eval_prelude — Lean vs HOL4 evaluation of the 41 hand-written definitions of `trusted_t3/CLT3_PreludeScript.sml`

The other trusted T3 theories are generated from Lean; `CLT3_Prelude` was transcribed by hand from Lean core (monad operations of
`Except` / `StateT σ (Except ε)`, monadic and plain list functions, `Std.HashMap.getD`, `Nat.log2` / `toDigits` / `repr`, string
functions, `Char` and `Lean.is*` predicates). Here every one of its 41 `Definition`s is compared with the real Lean function:
Lean computes the results (`Prelude.lean`, appended to `harness/eval_t2/Head.lean`), HOL4 evaluates the same applications with
`EVAL` (`eval.sml`) and the two printed S-expressions are compared as strings. Nothing outside this directory is touched;
`trusted_t2/` and `trusted_t3/` are only loaded.

Result (RESULT.txt): **41 of 41 definitions evaluated, 107,943 cases, 0 mismatches** (`ALL EQUAL`, exit 0; HOL wall time 77 s, of which `EVAL` 72 s; Lean 4.36.0, con-leche `4d398342`, HOL4 `bdc6917e`), 7 of 7 `REGION` theorems proved; 27 Lean-side cross-checks, 0 differences.

| file | role |
|---|---|
| `regen.sh` | regenerate `golden/` from the Lean checkout (`LEAN=<built con-leche checkout> sh regen.sh`; Lean 4.36.0; ~10 s) |
| `run.sh` | HOL4 side (one `hol` process, ~1.5 min); exit 0 iff every case is equal and the 7 `REGION` theorems are proved |
| `Imports.lean`, `Prelude.lean` | Lean side: inputs, the oracles (the real Lean functions), the Lean-side cross-checks |
| `eval.sml` | HOL4 driver: decoder / `EVAL` / printer / comparison (parser, decoder and printer copied from `harness/eval_t3/core.sml`) |
| `golden/<HOL constant>.tsv` | `CONST[:type instance] TAB arg1 TAB .. TAB argN TAB Lean's result`; `golden/LEAN_CROSSCHECKS.txt` |
| `mutate.py`, `MUTATION_RESULT.txt` | sensitivity check: one-line mutations of a COPY of `CLT3_PreludeScript.sml` in `scratch/` |
| `table.py` | the table below from `last_rows.tsv` |
| `RESULT.txt`, `last_rows.tsv` | output of the last full run |
| `Holmakefile` | `INCLUDES` for `hol` (no theory is built here) |

```
sh harness/eval_prelude/regen.sh      # Lean: golden/ (needs the built con-leche checkout; no lake build)
sh harness/eval_prelude/run.sh        # HOL4: compare; ALL EQUAL / exit 0
python3 harness/eval_prelude/mutate.py  # 17 mutations on copies, 2 HOL processes at a time (~15 min)
```

## How a case is evaluated
- A golden line names the HOL constant, optionally followed by `:<type instance>` (default: every type variable := `num`), the
  arguments and Lean's result, all in the grammar of `Head.lean` (numbers, `T`/`F`, strings, `[..]`, `none`/`(some a)`,
  `(pair a b)`, `(ok a)`/`(error e)`, `(c 955)` for a `Char`, `Name` constructors) plus `unit`.
- **Function arguments are data** that both sides turn into the same function: `(tbl [(pair k v) ..] d)` is "the first entry
  whose key equals the argument, else `d`" (Lean `Tbl.fn`, HOL an if-chain; curried functions are tables of tables). Three named
  test functions are defined on both sides in the TEST code: `(natrepr)` = Lean's `ToString Nat` instance / HOL `CL_Nat_repr`,
  `(id)` = Lean's `ToString String` instance / HOL `I`, `(stepfn mul bad)` = `fun b a => if a = bad then error (b + 1000*a) else ok (b*mul + a)`.
  `(inserts [(pair k v) ..])` is a hash map given by its insertions in order (HOL `FEMPTY |+ (k1,v1) |+ ..`).
- Monads: `Except Nat` and `StateT Nat (Except Nat)` (the checker: `Except CheckError`, `StateT CState (Except CheckError)`);
  the random tables are finite automata over states/elements `0..3` (or `0..4`) with error entries, so that the order of effects,
  the short-circuit on the first error, the state seen by each step and the final state all show in the result.
- Test-side `EVAL` rules, all kernel-proved in `eval.sml` (no oracle): `CL_Char_toNat (CL_Char_ofNatAux n) = n` and injectivity of
  `CL_Char_ofNatAux` on valid code points (`CL_Char` is an abstract type); HOL4's `k DIV 0 = 0`, `k MOD 0 = k`; injectivity and
  distinctness of the constructors of `CL_Name`, `CL_Except`. See "What EVAL needs" below.

## The 41 definitions
The `Datatype` `CL_Except` is the only other declaration of the theory; its constructors occur in every `Except` case.
"uses" = occurrences in the other `trusted_t3/*Script.sml`. In the type column `Except` = `CL_Except`, `Char` = `CL_Char`,
`String` = `CL_Char list`; type variables are renamed for reading (`s` state, `e` error).

| # | HOL constant | HOL type | Lean function (oracle) | in the checker (uses in trusted_t3) | cases | mismatches |
|---|---|---|---|---|---|---|
| 1 | `CL_Except_bind` | `(e,a) Except -> (a -> (e,b) Except) -> (e,b) Except` | `Bind.bind` at `Except Nat` (= `Except.bind`) | `Except (CheckError × Nat)`, `checkDeclsWith` (1) | 320 | 0 |
| 2 | `CL_Except_map` | `(a -> b) -> (e,a) Except -> (e,b) Except` | `Except.map` | `Except CheckError`, BlockShape (1) | 320 | 0 |
| 3 | `CL_Except_isOk` | `(e,a) Except -> bool` | `Except.isOk` (= `Except.toBool`) | the top statement `model_exists` (0 in definitions) | 40 | 0 |
| 4 | `CL_StateT_bind` | `(s -> (e, a # s') Except) -> (a -> s' -> (e,r) Except) -> s -> (e,r) Except` | `Bind.bind` at `StateT Nat (Except Nat)` (= `StateT.bind`) | `CheckCM = StateT CState (Except CheckError)` (1045) | 400 | 0 |
| 5 | `CL_StateT_pure` | `a -> s -> (e, a # s) Except` | `Pure.pure` at `StateT Nat (Except Nat)` | `CheckCM` (788) | 64 | 0 |
| 6 | `CL_StateT_throw` | `e -> s -> (e, a # s) Except` | `MonadExcept.throw` at `StateT Nat (Except Nat)` (`StateT.lift ∘ throwThe ε`) | `CheckCM` (253) | 64 | 0 |
| 7 | `CL_StateT_get` | `s -> (e, s # s) Except` | `MonadState.get` at `StateT Nat (Except Nat)` | `CheckCM` (4) | 40 | 0 |
| 8 | `CL_StateT_modifyGet` | `(s -> r) -> s -> (e,r) Except` | `MonadState.modifyGet` at `StateT Nat (Except Nat)` | `CheckCM` (6) | 300 | 0 |
| 9 | `CL_StateT_modify` | `(s -> s') -> s -> (e, unit # s') Except` | `modify` at `StateT Nat (Except Nat)` | `CheckCM` (8) | 300 | 0 |
| 10 | `CL_List_mapM_opt` | `(a -> b option) -> a list -> b list option` | `List.mapM` at `Option` | `Option` (4) | 423 | 0 |
| 11 | `CL_List_mapM_st` | `(a -> s -> (e, b # s) Except) -> a list -> s -> (e, b list # s) Except` | `List.mapM` at `StateT Nat (Except Nat)` | `CheckCM` (2) | 423 | 0 |
| 12 | `CL_List_forM_exc` | `a list -> (a -> (e,c) Except) -> (e,unit) Except` | `List.forM` at `Except Nat` (HOL instance c := unit) | `Except CheckError`, IotaReadC (2) | 423 | 0 |
| 13 | `CL_List_filterMapM_opt` | `(a -> b option option) -> a list -> b list option` | `List.filterMapM` at `Option` | `Option`, IndRec (1) | 423 | 0 |
| 14 | `CL_List_foldlM_exc` | `(b -> a -> (e,b) Except) -> b -> a list -> (e,b) Except` | `Array.foldlM` at `Except Nat` (default start 0, stop size; on `l.toArray`) | `Except (CheckError × Nat)`, the declaration fold of `checkDeclsWith` (1) | 422 | 0 |
| 15 | `CL_List_filterMap` | `(a -> b option) -> a list -> b list` | `List.filterMap` | (6) | 423 | 0 |
| 16 | `CL_List_findSomeQ` | `(a -> b option) -> a list -> b option` | `List.findSome?` | (1) | 423 | 0 |
| 17 | `CL_List_findIdxQ_go` | `(a -> bool) -> a list -> num -> num option` | `List.findIdx?.go` | auxiliary of `findIdx?` (0) | 423 | 0 |
| 18 | `CL_List_findIdxQ` | `(a -> bool) -> a list -> num option` | `List.findIdx?` | (7) | 423 | 0 |
| 19 | `CL_List_getLastQ` | `a list -> a option` | `List.getLast?` | (3) | 223 | 0 |
| 20 | `CL_List_headQ` | `a list -> a option` | `List.head?` | (9) | 223 | 0 |
| 21 | `CL_List_headD` | `a list -> a -> a` | `List.headD` | (1) | 223 | 0 |
| 22 | `CL_List_zipIdx` | `a list -> num -> (a # num) list` | `List.zipIdx l n` | start 0 (2) | 446 | 0 |
| 23 | `CL_List_eraseDups_loop` | `a list -> a list -> a list` | `List.eraseDupsBy.loop (· == ·)` | auxiliary of `eraseDups` (0) | 420 | 0 |
| 24 | `CL_List_eraseDups` | `a list -> a list` | `List.eraseDups` at `Nat` and at `ConLeche.Name` | `Name` (`nestFrameMates`) (1) | 504 | 0 |
| 25 | `CL_HashMap_getD` | `(k |-> v) -> k -> v -> v` | `Std.HashMap.getD` at `HashMap Nat Nat` and `HashMap Name (Array Name)` | `HashMap Name (Array Name)`, Justify (2) | 640 | 0 |
| 26 | `CL_Nat_log2` | `num -> num` | `Nat.log2` (run time: `lean_nat_log2`) | `natSizeBytes` (1) | 800 | 0 |
| 27 | `CL_Nat_digitChar` | `num -> Char` | `Nat.digitChar` | auxiliary (0) | 79 | 0 |
| 28 | `CL_Nat_toDigitsCore` | `num -> num -> num -> String -> String` | `Nat.toDigitsCore` | auxiliary (0) | 952 | 0 |
| 29 | `CL_Nat_toDigits` | `num -> num -> String` | `Nat.toDigits` | base 16, `Display.codeEscape` (1) | 499 | 0 |
| 30 | `CL_Nat_repr` | `num -> String` | `Nat.repr` (run time: `Nat.reprFast`) | `toString (n : Nat)` (20) | 531 | 0 |
| 31 | `CL_Bool_toString` | `bool -> String` | `toString (b : Bool)` (`instToStringBool`) | (1) | 2 | 0 |
| 32 | `CL_String_intercalate_go` | `String -> String -> String list -> String` | `String.intercalate.go` (private constant of `Init.Data.String.Defs`) | auxiliary (0) | 216 | 0 |
| 33 | `CL_String_intercalate` | `String -> String list -> String` | `String.intercalate` | (1) | 445 | 0 |
| 34 | `CL_List_toString` | `(a -> String) -> a list -> String` | `List.toString` with the instances `ToString Nat`, `ToString String` and table-defined `ToString Nat` | `ToString Name` (`Name.render`) (4) | 473 | 0 |
| 35 | `CL_Char_isAlpha` | `Char -> bool` | `Char.isAlpha` | auxiliary of `isIdFirst` (0) | 13659 | 0 |
| 36 | `CL_Char_isAlphanum` | `Char -> bool` | `Char.isAlphanum` | auxiliary of `isIdRest` (0) | 13659 | 0 |
| 37 | `CL_Char_toUpper` | `Char -> Char` | `Char.toUpper` | `Display.codeEscape` (1) | 13659 | 0 |
| 38 | `CL_Lean_isLetterLike` | `Char -> bool` | `Lean.isLetterLike` | auxiliary (0) | 13659 | 0 |
| 39 | `CL_Lean_isSubScriptAlnum` | `Char -> bool` | `Lean.isSubScriptAlnum` | auxiliary (0) | 13659 | 0 |
| 40 | `CL_Lean_isIdFirst` | `Char -> bool` | `Lean.isIdFirst` | Kernel/Name (1) | 13659 | 0 |
| 41 | `CL_Lean_isIdRest` | `Char -> bool` | `Lean.isIdRest` | Kernel/Name (1) | 13659 | 0 |
| | **total** | | | | **107943** | **0** |

Four HOL constants have a more general type than the Lean function (a remark, not a difference: at Lean's types they are the
same function): `CL_StateT_bind` (the state type may change between the two computations and the final result need not be a
pair), `CL_StateT_modifyGet` (`s -> r` with `r` not forced to be `a # s`), `CL_StateT_modify` (`s -> s'`), `CL_List_forM_exc`
(the callback's result type is free, Lean: `PUnit`). `CL_StateT_bind`, `CL_StateT_modifyGet` and `CL_List_forM_exc` are therefore
evaluated at an explicit type instance (first column of their golden lines).

## What EVAL needs (nothing is "not evaluated")
All 41 definitions are evaluated by `EVAL`, on every golden case, but not with the bare compset:
- **`CL_Char` is an abstract type** (`new_type_definition`), so `CL_Char_toNat (CL_Char_ofNatAux n)` does not compute. The seven
  definitions that read `CL_Char_toNat` (`CL_Char_isAlpha`, `CL_Char_isAlphanum`, `CL_Char_toUpper`, `CL_Lean_isLetterLike`,
  `CL_Lean_isSubScriptAlnum`, `CL_Lean_isIdFirst`, `CL_Lean_isIdRest`) need the test-side theorem
  `CL_Char_toNat (CL_Char_ofNatAux n) = n` for valid `n` (proved in `eval.sml` from `CL_Char_bij`). Measured with `NOCHAR=1`:
  all 7 × 13,659 cases of these files stay stuck, plus the 12 + 25 cases of `CL_HashMap_getD` / `CL_List_eraseDups` whose `Name`
  keys need `=` on strings; every other case is unaffected.
- **Base 0**: `CL_Nat_toDigitsCore 0 …` reaches `n MOD 0` and `n DIV 0`. HOL4 proves `k DIV 0 = 0`, `k MOD 0 = k`
  (`arithmeticTheory.DIV_0`, `MOD_0`: Lean's values), but they are not in the compset; `eval.sml` adds them. Without them
  (`NODIV0=1`) the 43 base-0 cases of `CL_Nat_toDigits` and the 126 of `CL_Nat_toDigitsCore` do not reach a literal (run on the
  first 30: 28 stuck terms such as `if 1 DIV 0 = 0 then …`, 2 time-outs, since EVAL then unfolds the recursion under the undecided `if`).
  The checker only uses bases 10 and 16.
- `CL_HashMap_getD`: `FLOOKUP` on a `|+` chain computes out of the box (`FLOOKUP_UPDATE` is in the compset) as soon as `=` on the
  keys is decidable.

## Lean-side cross-checks (`golden/LEAN_CROSSCHECKS.txt`, all 0 differences)
The recorded oracle against a second Lean route to the same function: `bind`/`pure`/`get`/`throw` of the class instances against
`Except.bind`, `StateT.bind`, `StateT.pure`, `StateT.get`, `StateT.lift (throw e)`; `Array.foldlM` (run time `foldlMUnsafe`)
against `List.foldlM`; `Nat.repr` (run time `Nat.reprFast`) against `toString` and `String.ofList (Nat.toDigits 10 n)`;
`Nat.toDigits` against `toDigitsCore`; `eraseDups`/`findIdx?`/`intercalate` against their auxiliary functions; `Nat.log2` (run
time `lean_nat_log2`) against the equation `Nat.log2_def` (which is the HOL definition; the Lean file also type-checks
`example : ∀ n, n.log2 = if 2 ≤ n then (n / 2).log2 + 1 else 0 := Nat.log2_def`) and against `2^k ≤ n < 2^(k+1)`.
**All scalar values for the seven `Char` functions**: `golden/` holds every code point of `[0, 0x2D00) ∪ [0x1D400, 0x1D800)`
(plus boundaries and a stride elsewhere); Lean runs the seven functions on each of the other 1,099,520 scalar values (all `false`,
`toUpper c = c`), and `eval.sml` proves the same statement about the seven HOL definitions (`REGION` lines; kernel-checked,
test side). So, for these seven, equality on the golden inputs gives equality on all 1,112,064 scalar values.

## Mutation sensitivity (`MUTATION_RESULT.txt`)
17 one-line semantic mutations, each applied to a COPY of `CLT3_PreludeScript.sml` in `scratch/m<N>/` (own `Holmakefile`, `INCLUDES` = `trusted_t2` only), the copy rebuilt with `Holmake`, then the whole `golden/` evaluated against it (`run.sh` with `RUNDIR`). **17 of 17 detected.** `MUTATION_RESULT.txt` also records, per run, the definition HOL really loaded (the mutated one).

| # | definition | mutation | detected | cases noticing / cases (its golden file) | also noticed by |
|---|---|---|---|---|---|
| 0 | `CL_Lean_isLetterLike` | range bound off by one (omega U+03C9 excluded): `(0x3b1 <= v /\ v <= 0x3c9 /\ v <> 0x3bb)` → `(0x3b1 <= v /\ v <= 0x3c8 /\ v <> 0x3bb)` | yes | 1/13659 | CL_Lean_isIdFirst 1/13659, CL_Lean_isIdRest 1/13659 |
| 1 | `CL_Lean_isSubScriptAlnum` | range bound off by one (U+209D included): `(0x2090 <= v /\ v <= 0x209c)` → `(0x2090 <= v /\ v <= 0x209d)` | yes | 1/13659 | CL_Lean_isIdRest 1/13659 |
| 2 | `CL_Nat_repr` | wrong base (10 -> 16): `CL_Nat_repr n = CL_Nat_toDigits 10 n` → `CL_Nat_repr n = CL_Nat_toDigits 16 n` | yes | 521/531 | CL_List_toString 40/473 |
| 3 | `CL_String_intercalate_go` | swapped operands (separator after the element): `CL_String_intercalate_go (acc ++ s ++ a) s as` → `CL_String_intercalate_go (acc ++ a ++ s) s as` | yes | 120/216 | CL_String_intercalate 299/445 |
| 4 | `CL_StateT_bind` | state not threaded (continuation gets the old state): `(\(a, s'). f a s')` → `(\(a, s'). f a s)` | yes | 236/400 | CL_List_mapM_st 311/423 |
| 5 | `CL_Nat_digitChar` | off by one (digit 15 is no longer 'f'): `else if n < 16 then CL_Char_ofNat (87 + n)` → `else if n < 15 then CL_Char_ofNat (87 + n)` | yes | 1/79 | CL_Nat_toDigits 24/499, CL_Nat_toDigitsCore 64/952 |
| 6 | `CL_List_filterMapM_opt` | dropped element (kept results are not consed): `\| SOME bs => SOME (case ob of NONE => bs \| SOME b => b :: bs)))` → `\| SOME bs => SOME (case ob of NONE => bs \| SOME b => bs)))` | yes | 250/423 | - |
| 7 | `CL_List_forM_exc` | order of effects reversed (the LAST failing element's error): `CL_List_forM_exc (a :: as) f = CL_Except_bind (f a) (\u. CL_List_forM_exc as f)` → `CL_List_forM_exc (a :: as) f = CL_Except_bind (CL_List_forM_exc as f) (\u. f a)` | yes | 49/423 | - |
| 8 | `CL_Nat_toDigits` | fuel off by one (n + 1 -> n): `CL_Nat_toDigits base n = CL_Nat_toDigitsCore base (n + 1) n []` → `CL_Nat_toDigits base n = CL_Nat_toDigitsCore base n n []` | yes | 37/499 | CL_List_toString 125/473, CL_Nat_repr 1/531 |
| 9 | `CL_List_foldlM_exc` | swapped arguments (f a init): `CL_Except_bind (f init a) (\b. CL_List_foldlM_exc f b as)` → `CL_Except_bind (f a init) (\b. CL_List_foldlM_exc f b as)` | yes | 314/422 | - |
| 10 | `CL_Char_toUpper` | range bound off by one ('z' not upper-cased): `CL_Char_toNat c <= 122 then CL_Char_ofNat (CL_Char_toNat c - 32)` → `CL_Char_toNat c < 122 then CL_Char_ofNat (CL_Char_toNat c - 32)` | yes | 1/13659 | - |
| 11 | `CL_List_findIdxQ_go` | index step off by one (i + 1 -> i + 2): `if p a then SOME i else CL_List_findIdxQ_go p as (i + 1)` → `if p a then SOME i else CL_List_findIdxQ_go p as (i + 2)` | yes | 107/423 | CL_List_findIdxQ 107/423 |
| 12 | `CL_Nat_log2` | comparison off by one (n >= 2 -> n > 2): `if n >= 2 then CL_Nat_log2 (n DIV 2) + 1 else 0` → `if n > 2 then CL_Nat_log2 (n DIV 2) + 1 else 0` | yes | 483/800 | - |
| 13 | `CL_Lean_isIdRest` | wrong constant ('!' = 33 -> 34): `CL_Char_toNat c = 39 \/ CL_Char_toNat c = 33 \/` → `CL_Char_toNat c = 39 \/ CL_Char_toNat c = 34 \/` | yes | 2/13659 | - |
| 14 | `CL_List_eraseDups_loop` | result not reversed (last occurrence order): `CL_List_eraseDups_loop [] bs = REVERSE bs` → `CL_List_eraseDups_loop [] bs = bs` | yes | 401/420 | CL_List_eraseDups 464/504 |
| 15 | `CL_List_headD` | wrong branch (the fallback is returned for a non-empty list): `CL_List_headD (a :: as) d = a` → `CL_List_headD (a :: as) d = d` | yes | 220/223 | - |
| 16 | `CL_List_mapM_st` | order of effects reversed (tail before head: state threading and first error): `CL_StateT_bind (f a) (\b. CL_StateT_bind (CL_List_mapM_st f as) (\bs. CL_StateT_pure (b :: bs)))` → `CL_StateT_bind (CL_List_mapM_st f as) (\bs. CL_StateT_bind (f a) (\b. CL_StateT_pure (b :: bs)))` | yes | 277/423 | - |

## Caveats
- Sampled inputs (a few hundred per function; fewer where the input space is small: `Bool.toString` 2, `Except.isOk` 40,
  `StateT.get` 40, `pure`/`throw` 64, `digitChar` 79), except the seven `Char` functions (all scalar values, by the argument above).
- The oracles are the functions Lean RUNS: `Nat.repr` is `Nat.reprFast` (`implemented_by`), `Nat.log2` is `lean_nat_log2`
  (`extern`), `Array.foldlM` is `foldlMUnsafe` (`implemented_by`), `List.filterMap` and `List.zipIdx` are their `@[csimp]`
  tail-recursive versions. Their logical definitions are covered by the cross-checks listed above (`repr`, `foldlM`, `log2`) or
  by Lean's own `csimp` theorems (`filterMap_eq_filterMapTR`, `zipIdx_eq_zipIdxTR`; read, not run).
- Monads and containers are instantiated at `Nat` (and `Name` for `eraseDups` / `HashMap.getD`); function arguments are finite
  tables and three named functions. `List.toString` is not run with `Name.render`, the instance the checker uses
  (`CL_Name_render` is in a generated theory that does not load next to a mutated prelude).
- `HashMap`: only `getD` on maps built by `insert` (repeated keys included); the other `HashMap`/`HashSet` encodings are in the
  generated theories, not here.
- These are tests, not theorems: the test-side rules are kernel-proved, but equality with Lean is observed on the inputs only.
