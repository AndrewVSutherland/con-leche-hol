# harness/eval_coremap3 — probes of the Lean-core → HOL4 table of tier T3 (`harness/t3/coremap3.py`)

The trusted T3 theories are generated from Lean's elaborated terms; every Lean CORE constant in them is replaced by a HOL term
according to `harness/t3/coremap3.py` (74 constants, some with one branch per type / monad / instance). `STATEMENT_MAP_T3.md` says
these entries were "checked only by reading, by types, and by the six evaluated functions". Here each entry and branch is probed:
Lean evaluates the REAL core function on edge-case inputs (`Probes3.lean`), HOL4 evaluates the HOL term the table produces for the
entry on the same inputs (`eval.sml`, `EVAL`), and the two printed S-expressions are compared as strings. Nothing outside this
directory is touched; `trusted_t2/` and `trusted_t3/` are only loaded.

Result of the last run (`RESULT.txt`, `RESULT_TABLE.md`): **113 probe rows over the 74 constants, 36,472 cases, 0 mismatches**
(`ALL EQUAL`, exit 0; HOL wall time 54 s, of which `EVAL` 42 s; Lean 4.36.0, con-leche `4d398342`, HOL4 `bdc6917e`).
28 Lean-side cross-checks, 0 differences. Sanity check (`SANITY_RESULT.txt`): 37 deliberately wrong HOL translations, 37 noticed.

| file | role |
|---|---|
| `mktemplates.py` → `templates.tsv` | the HOL term of every entry and branch, produced by the generator's own translation (see below) |
| `regen.sh` | Lean side: `golden/` from the Lean checkout (`LEAN=<built con-leche checkout> sh regen.sh`; ~15 s; no `lake build`) |
| `Imports.lean`, `Probes3.lean` | the inputs, the oracles (the real Lean functions), the Lean-side cross-checks, 8 kernel-checked (`decide`) edge cases |
| `run.sh`, `eval.sml` | HOL4 side (one `hol` process, ~1 min); exit 0 iff every case of every probe is equal |
| `golden/<probe id>.tsv` | `id TAB arg .. TAB arg TAB Lean's result`; `golden/LEAN_CROSSCHECKS.txt`, `LEAN_STDERR.txt`, `INSTANCES_PROBES.txt` |
| `sanity.sh`, `mkwrong.py` → `wrong.tsv`, `SANITY_RESULT.txt` | wrong translations evaluated against the same golden files |
| `table.py` → `RESULT_TABLE.md` | the table of entries (HOL term, uses, cases, mismatches) from the last run |
| `Instances.lean`, `instances.py` → `INSTANCES_CHECKER.txt` | the class instances of the probe expressions / of the checker's occurrences |
| `RESULT.txt`, `last_rows.tsv` | output of the last full run |
| `Holmakefile` | `INCLUDES` for `hol` (no theory is built here, no `Holmake` is run) |

```
LEAN=<con-leche checkout> sh harness/eval_coremap3/regen.sh   # Lean: golden/
python3 harness/eval_coremap3/mktemplates.py > harness/eval_coremap3/templates.tsv   # only when the table changes (run.sh checks it)
sh harness/eval_coremap3/run.sh                               # HOL4: compare; ALL EQUAL / exit 0
python3 harness/eval_coremap3/table.py > harness/eval_coremap3/RESULT_TABLE.md
sh harness/eval_coremap3/sanity.sh                            # 37 wrong translations (~15 s)
```

## The HOL term is the table's own output
`mktemplates.py` does not re-type the table. It builds the real generator object (`gen3.Gen3`, whose `coremap.CORE` is updated with
`coremap3.CORE3`), takes a REAL occurrence of the constant from `harness/t3/export.jsonl` (the elaborated terms the generator reads)
whose type / monad / instance arguments select the branch, keeps these arguments (and proofs, default arguments) verbatim, replaces
only the value arguments by Lean variables `a<position>`, and prints `Gen3.t` of that application with `gen.flat`: the text the
generator writes into a theory. Example: `Array.set!` in `Cached.getAppArgsArrGo` gives `LUPDATE a3 a2 a1`. `Char.toUpper` and
`Lean.isIdRest` occur only unapplied (`\x. CL_Char_toUpper x`, the generator's eta-expansion). Five rows have no occurrence in T3
(`LE.le`/`LT.lt` at `Int` and `UInt64`, `PUnit.unit`): hand-built type arguments (column `source`). `mktemplates.py` fails if an
occurrence of an entry in the T3 declarations falls under no row; `run.sh` fails (exit 2) if `templates.tsv` is not its current output.
`eval.sml` parses `\(a_i:type) .. . (<template>)` with HOL4's parser, all 58 `CLT3_*` theories loaded, prints the theory of every
constant (`out/templates_parsed.tsv`: `list$LUPDATE`, `rich_list$COUNT_LIST`, `indexedLists$MAPi`, `list$isPREFIX`, `words$word_ls`, ..)
and counts the instances of each term in the stored T3 theorems (`out/uses.tsv`): every row with a Lean use has instances there.

## How a case is evaluated
- Arguments and results use the grammar of `harness/eval_t2/Head.lean` and `harness/eval_prelude` (numbers, `T`/`F`, strings,
  `[..]`, `none`/`(some a)`, `(pair a b)`, `(ok a)`/`(error e)`, `(c 955)`, constructors, `unit`), plus `(inl a)`/`(inr b)`,
  `(rec ..)` (a record), numbers at word types, `-5` at `int`. Functions are data: `(tbl [(pair k v) ..] d)` (first matching key,
  else `d`; Lean `Tbl.fn`, HOL an if-chain). `Array` values travel as lists, hash containers as the list of their insertions
  (`(inserts [(pair k v) ..])` = `FEMPTY |+ ..`; a hash set inserts `(k, ())`); a finite-map result is printed as its association
  list sorted by key text, each binding read back with `FLOOKUP` under `EVAL`.
- Types: polymorphic functions at `Nat`; where a class instance decides the result, also at the checker's types with its instances:
  `Array.contains` at `NestKey`, `List.eraseDups` at `Name`, `HashSet` at `Name` and `Expr`, `HashMap.size` at `Name` and
  `Expr × List Expr × Nat`, `HashMap.getD` at `Name ↦ Array Name`, `toString` at `Name` (the generated `CL_Name_render`, 1,328 names)
  and `List Name`, `<`/`≤` at `Nat`, `Int`, `UInt32`, `UInt64`, `++` at `List`, `Array`, `Array ++ List`, `String`. Monads: `Option`,
  `Except Nat`, `StateT Nat (Except Nat)`, and the latter through monad-generic definitions. `golden/INSTANCES_PROBES.txt` against
  `INSTANCES_CHECKER.txt`: the probe expressions resolve to the same instance constants as the checker's occurrences (read, not
  compared by a script).
- Edge cases: index equal to / beyond the size and ≥ 2^32, 2^64 (`Array.set!`); `Char.ofNat` on the surrogate gap ± 6, 0x110000 ± 6,
  2^31, 2^32 + k, 2^64 + k; 1- to 4-byte characters, NUL, 600-character strings; `Nat` keys with equal hashes (`k`, `k + 2^64`,
  `k + 2^65`), keys inserted two and three times, names that print alike (`a.b` as two components / one); 2^31 and 2^63 for the
  unsigned comparisons; every range bound ± 1 of `Display.unsafeChar` and the 512-character cap in `Name.render`.

## What EVAL needs (test side, kernel-proved in `eval.sml`; nothing is added to the trusted theories)
- `CL_Char` is an abstract type: `CL_Char_toNat (CL_Char_ofNatAux n) = n` and injectivity of `CL_Char_ofNatAux` on valid code
  points (as `harness/eval_prelude`); injectivity/distinctness of the `CL_` constructors for `=` on names, expressions, `NestKey`.
- `Std.HashMap.isEmpty` = `m = FEMPTY`: stock `EVAL` stops at `FEMPTY |+ (0,0) = FEMPTY` (measured with `NOFMAP=1`: 44 of the 49 cases of
  each of the two `isEmpty` rows stuck, i.e. every non-empty map); the rule `(f |+ (k,v) = FEMPTY) = F` (from `finite_mapTheory.NOT_EQ_FEMPTY_FUPDATE`) is added.
- Everything else computes with the stock compset (`CARD (FDOM m)`, `x IN FDOM s`, `<<=`, `LUPDATE`, `MAPi`, words, integers).

## Not probed, and why
- `Bind.bind` / `Pure.pure` / `MonadExcept.throw` at the monads `fueled` and `pair`, `List.mapM` at `Except`: their HOL constants
  (`CL_FueledM_*`, `CL_PairM_*`, `CL_List_mapM_exc`) are defined in `harness/t3/lemmas/`, not in the trusted theories; the trusted
  generator cannot reach `fueled`/`pair`, and no T3 declaration uses `List.mapM` at `Except`.
- `xs[i]` (`GetElem.getElem`) out of range: the Lean term needs a proof of `i < size`, so there is no Lean value to compare with
  (HOL `EL i xs` is then unspecified); in range it is probed (2,166 cases).
- Entries of the FIRST table (`harness/t2/coremap.py`) that T3 uses at new types (`OfNat`/`==` at `UInt32`, `getElem?` at `Array`,
  `HashMap.insert`/`getElem?` at product keys): probed by `harness/eval_t2` at `Nat`; here only where a probe passes through them
  (`Name.render`: `UInt32` literals and `==`; the hash-container inputs: `HashMap.insert`).
- How the generator nests the terms (parentheses, precedence of `IN`, `<<=`, `|+`): each entry is evaluated on its own; nested uses
  only inside `CL_Name_render` (`++`, `LENGTH`, `FOLDL`, `word_ls`, `REPLICATE`, `INL`/`INR`, ..).

## Observations (no mismatch)
- `Array.set!` out of range: the compiled function prints `Error: index out of bounds` on standard error (a panic message; 2,475 times
  in `regen.sh`, `golden/LEAN_STDERR.txt`) and returns the array unchanged, which is the value of the logical definition
  (`Array.setIfInBounds`) and of `LUPDATE`. The checker's only use (`getAppArgsArrGo`) writes positions below the size of an array of
  the spine's length.
- The oracles are the functions Lean RUNS (`Array.set!` is `lean_array_set`, strings are UTF-8 byte arrays, `Nat.log2` is
  `lean_nat_log2`, ..). `golden/LEAN_CROSSCHECKS.txt` compares them with a second route (`set!` with `List.set`, `String.length` with
  `toList.length`, `startsWith` with `List.isPrefixOf`, unsigned comparison with `toNat`, ..); 8 `example .. := by decide` in
  `Probes3.lean` check edge cases of the logical definitions in Lean's kernel (`Char.ofNat` on 0xD800, 0xDFFF, 0x110000; `set!` at the size).

## Caveats
- Sampled inputs: equality with Lean is observed on the golden inputs only (a few hundred to 2,500 per row; fewer where the input
  space is small: `Bool.not` 2, `guard` 2, `PUnit.unit` 1, `∅` 1 each, `Option.isNone` 8).
- Polymorphic entries are evaluated at `Nat` (and at the types listed above); for functions without a class argument the element
  type cannot change the result, which is an argument, not a test.
- "Lean uses" in the table counts occurrences in elaborated terms (instance arguments repeat subterms): an upper bound.
