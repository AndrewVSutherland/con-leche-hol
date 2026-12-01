# STATEMENT_MAP_T2 — the 18 rules-tier soundness theorems (real checker): Lean ↔ HOL4

Lean: `ConLeche/Model/Rules/Sound.lean` (commit 4d39834). HOL4: `trusted_t2/` — `CLT_Prelude` (hand-written, 97 lines) + 67 generated
theories `CLT_<Lean path>` (5779 lines in all) + `TOP_STATEMENTS.txt` (the 18 statements). Per-declaration pairing: `docs/check_t2/pairing.tsv`
(Lean name, theory, HOL name, kind) and the pointer comment `(* Lean: name  file:lines *)` above every HOL declaration.
Regenerate and compare: `sh harness/regen_check.sh <con-leche checkout>`; the other files of `docs/check_t2/` record checks of the trusted text.

## How the text was produced
`harness/t2/Export.lean` dumps Lean's *elaborated* declarations (type, the unfolding equation `f.eq_def`, constructor types, structure
fields, the patterns of every `match`) as S-expressions; `harness/t2/gen.py` prints them as HOL4 through one table of Lean-core constants
(`harness/t2/coremap.py`, 100 entries; an unknown constant aborts). `match` on parameters becomes pattern clauses in Lean's row order,
any other `match` a `case`; implicit, instance and proof arguments never appear. Hand-written: `CLT_Prelude`, four termination
arguments and one lemma (`harness/t2/manual.py`), nothing else. `trusted_t2/` equals the generator's output (checked by the script).

## Trusted set: 506 Lean declarations
The given closure has 487 definitions + 18 roots = 505 (502 text blocks: three are computed fields). It lacks `ConLeche.Level.byCases`
(Level.lean:127; called by `imaxRules` in the same `mutual` block) — added. `SetTheory.empty_exists` (a theorem) enters only through
`empty := Classical.choose empty_exists`; its statement is the predicate of `CL_SetTheory_empty`.
474 have a HOL declaration (432 `Definition`, 17 `Datatype`, 19 relations in 6 `Inductive`s with **84 rules**, 3 Prop-structures, the class,
`EnvModel`, 1 uninterpreted constant), 18 are the top statements, **14 are erased** (below).

## Encoding decisions (exact)
| Lean | HOL4 |
|---|---|
| names | `CL_` + Lean name without `ConLeche.`; `.`→`_`, `?`→`Q`, `₁`→`1`, Greek spelled out. Constructors `CL_Expr_app`; rules `CL_Rules_Red_iota`. Record fields keep the Lean name. Variables: Lean's binder names (`φ`→`phi`, `Δa`→`Deltaa`, `e₁`→`e1`); names that are HOL constants/tokens double the last letter (`T`→`TT`, `val`→`vall`, `as`→`ass`); a clashing inner binder gets a digit (`memo1`). |
| universe levels, `V : Type w`, `{α}` | type variables; explicit `V` arguments dropped. No declaration quantifies over types inside a proposition. |
| `class SetTheory V` | record `'V CL_SetTheory_ops` (6 operations) + predicate `CL_SetTheory L` (8 laws, Lean order). `[SetTheory V]` in a signature = first argument `L`; in a theorem = hypothesis `CL_SetTheory L`. `x ∈ˢ A` = `L.Mem x A`. **Never an axiom.** |
| `structure EnvModel (env)` (data `acval` + 7 proofs) | predicate `CL_Model_EnvModel L env acval`. A binder `m : EnvModel V env` is a variable `m` *of the type of `acval`*; `m.acval` is `m`; theorems get the hypothesis `CL_Model_EnvModel L env m`. Definitions taking `m` are total in `m`. |
| Prop-structures `EnvWF`, `TowerOk`, `RulesInputs` | conjunction of the fields, Lean order. |
| data structures (`ConstantVal`, `RecRule`, `IndCaps`, `ProjTable`, `ProjEntry`, `Env`) | records; literals always list every field (defaults and `{ r with … }` come expanded from the elaborator). `Array Expr` = `list`. |
| `Name`, `Level`, `Expr`, `Literal`, `Term`, `BConst`, … | `Datatype`, constructors in Lean order. |
| `@[computed_field]` `Name.hashData`, `Level.hashData`, `Expr.data` | ordinary recursive definitions (Lean's own logical meaning); pointer = the inductive's lines. |
| `opaque natBigHash`; core `opaque mixHash`, `String.hash` | `new_constant` — uninterpreted, no axiom, no definition (listed by the checks as the only 3 constants without a theorem). |
| `UInt64`/`UInt32` | `word64`/`word32`; `/ %` = `word_div word_mod`; `max` = `CL_UInt64_max` (Lean `maxOfLe`); `ofNat`=`n2w`, `toNat`=`w2n`, width changes `w2w`; shifts by the literal amounts. |
| `Std.HashMap Expr Nat` (`bvarBoundGo` only) | finite map `CL_Expr |-> num` (`FLOOKUP`, `|+`, `FEMPTY`). **Not literal** (quotient of Lean's bucket structure). |
| `String`, `Char` | `CL_String = CL_Char list`; `CL_Char` = type definition of the Unicode scalar values over `num`; `"abc"` = `CL_Str "abc"`; non-ASCII literals as code points. |
| `Decidable`, `decide`, `if`, `Bool`/`Prop`, `= true` | `bool`; `b = true` is `b`, `b = false` is `~b`. |
| `==`, `!=` | `=`, `<>`. All 7 `BEq` instances used are lawful (`docs/check_t2/LAWFUL_BEQ.txt`, proved by Lean's instance resolution during export). |
| `hash x` | the instance's function: `n2w n` (Nat), `CL_String_hash s`, `CL_Name_hashData n`, `CL_Literal_hash l`, `CL_Expr_hash e`. |
| `default` (Expr, Term) | `CL_instInhabitedExpr` (= `CL_Expr_bvar 0`), `CL_Term_instInhabitedTerm` (= `CL_Term_Term_bvar 0`). |
| `Classical.choose h` (`h : ∃ x, p x`), `if h : c then … else …` | `@x. p x`, `if c then … else …`. `empty = @e. !z. ~L.Mem z e`. |
| `Option` `do`, `if ← c` | `case c of NONE => NONE | SOME ok => …`. |
| `Int` | `int`. `Nat` `/ %` = `DIV MOD` (this HOL: `k DIV 0 = 0`, `k MOD 0 = k`, as Lean); `Nat.land/lor/xor/shiftLeft/shiftRight` transcribed in `CLT_Prelude`. |
| recursion | structural: automatic. `leqCore/rest/imaxRules/byCases` (one mutual `Definition`), `instantiateList`, `denote`, `IOHered`: `Termination` blocks; the last two use the proved lemma `CLT_sizeB_instantiate1` placed in `CLT_Verify_Denote`. |
| a discriminant used on the right of its own row (`| .succ s, _ => leqCore fuel s r …`) | the row's variable is named like the discriminant, or the pattern is written out (`rest fuel (CL_Level_param n) (CL_Level_max x y) = … leqCore fuel (CL_Level_param n) x …`). |
| theorem statements | each Lean binder is a ∀; `A → B` is `A ==> B`; nesting as in Lean's elaborated type. Numerals and `<`, `+` are read with `numLib.prefer_num ()` (every theory and check does this; proof scripts must too). |

## Erased (14) — no HOL object
`Literal.decEq`, `Name.decEq`, `Level.decEq`, `Expr.decEq` and their four `DecidableEq` instances (type `Decidable (a = b)`: HOL `=`);
`instBEqLevel`, `Expr.instBEq`, `instBEqName` (their functions `X.beq a b := decide (a = b)` are defined as `CL_X_beq a b <=> a = b` and
every `==` is written `=`); `instHashableName`, `instHashableLiteral`, `instHashableExpr` (the function is written at each use).

## Not literal — to be accepted by the reviewer
1. `Std.HashMap` as a finite map (one definition). 2. Opaque hashes as uninterpreted constants. 3. `Char` as a type definition, `String` as
`Char list`. 4. `EnvModel` as a predicate on `acval`. 5. Every `==` as `=`. 6. Or-patterns (`| .max l r | .imax l r => …`) are two clauses;
`{ r with … }` and default fields are written out. 7. 38 definitions with overlapping rows are stored by HOL in expanded form
(`docs/check_t2/TRUSTED_DEFS_AS_PROVED.txt`; list in `hol_checks.txt`). 8. One proved lemma and four termination proofs live in trusted theories.

## Checks (`docs/check_t2/`)
| file | what it shows |
|---|---|
| `COVERAGE.txt` | 506/506 trusted Lean declarations: 474 HOL declarations, 18 statements, 14 erased with reason; no other pointer. |
| `hol_checks.txt` | 68 theories, 1027 stored theorems, 0 oracle/axiom tags, 0 axioms; 3 uninterpreted constants; **523/523** constants have the type computed independently (`check_t2.py types`) from the Lean signature; **84/84** rules and 396/434 definitions are, as stored by the kernel, equal to a second rendering with every binder typed and every operator parenthesised (the other 38: overlapping patterns); all 259 variable names parse as variables; the 18 top statements parse, closed, boolean. |
| `RULES_CHECK.txt` | independent of gen.py: every rule read back from the kernel (`rules_dump.txt`) against the Lean constructor type — number and order of variables, number of premises, and **every application of a relation, constructor, projection or project function argument by argument** (389 applications, 897 variable occurrences). A swapped argument is a failure. |
| `EVAL_CHECK.txt` | Lean `#eval` = HOL4 `EVAL` on 3523 values of 36 definitions (levels: `leq`, `isEquiv`, `simplify`, …; the 16 basis pins through `pinnedInfo`, `atLps`, `instantiate1`, `instantiateList`, `stripPis`, `openPisAtFvars`, `fvarLeaves`, …; `natOpResult` incl. division by 0 and bit operations; literals). |
| `LAWFUL_BEQ.txt`, `TRUSTED_DEFS_AS_PROVED.txt`, `pairing.tsv`, `expected_types.tsv`, `explicit_terms.txt` | supporting data. |

Limits. The constant table `coremap.py` is common to generation and to the rendering check: an argument swapped *in a table entry* (e.g. of
`List.take`) is caught only by `EVAL_CHECK` (which exercises most entries but not `FOLDL`, `FIND`, `ZIP`, `MIN`, the `HashMap` and word
entries) and by reading the 100-line table. Definitions over `V`, the relations and the Sem predicates are not evaluated. `Expr_data`/`bvarB`
cannot be evaluated (opaque hash).

## Theories (dependency order)
| theory | lines | Lean declarations | content |
|---|---|---|---|
| `CLT_Prelude` | 96 | 0 | hand-written: Lean core (`Char`, `String`, `Option.getD`, `List.getD`, `Nat.bitwise/land/lor/xor/shiftLeft/shiftRight`, `maxOfLe`), opaque `mixHash`, `String.hash` |
| `CLT_Kernel_MixHash` | 15 | 1 | 1 Definition |
| `CLT_Kernel_Name` | 26 | 7 | 1 Datatype, 2 Definition, 1 erased: instance `Hashable`: its function is written at each use, 2 erased: decision procedure for equality, 1 erased: instance `BEq`: its function is written at each use |
| `CLT_Kernel_NatHash` | 9 | 1 | 1 uninterpreted constant |
| `CLT_Kernel_Expr` | 221 | 38 | 3 Datatype, 6 erased: decision procedure for equality, 24 Definition, 1 erased: auxiliary constant of the derived `Inhabited` instance, 2 erased: instance `BEq`: its function is written at each use, 2 erased: instance `Hashable`: its function is written at each use |
| `CLT_Kernel_Env` | 143 | 15 | 9 Datatype, 6 Definition |
| `CLT_Kernel_PropWhen` | 45 | 6 | 1 Datatype, 5 Definition |
| `CLT_Kernel_Level` | 243 | 21 | 21 Definition |
| `CLT_Kernel_Basis_Builder` | 118 | 22 | 22 Definition |
| `CLT_Kernel_Basis_Names` | 127 | 21 | 21 Definition |
| `CLT_Kernel_Basis_And` | 11 | 1 | 1 Definition |
| `CLT_Kernel_ExprOps` | 286 | 23 | 23 Definition |
| `CLT_Kernel_PropRead` | 154 | 14 | 14 Definition |
| `CLT_Kernel_CoreDefs` | 655 | 67 | 67 Definition |
| `CLT_Kernel_Basis_Eq` | 79 | 4 | 4 Definition |
| `CLT_Kernel_Basis_Nat` | 84 | 7 | 7 Definition |
| `CLT_Kernel_Basis_Quot` | 155 | 10 | 10 Definition |
| `CLT_Kernel_Basis_Empty` | 30 | 2 | 2 Definition |
| `CLT_Kernel_Basis_False` | 30 | 2 | 2 Definition |
| `CLT_Kernel_Inductives_IotaEq` | 20 | 1 | 1 Definition |
| `CLT_Kernel_Basis` | 44 | 3 | 3 Definition |
| `CLT_SetTheory_Core` | 54 | 4 | 3 Definition, 1 record of operations + predicate of laws |
| `CLT_SetTheory_Derive_Pair` | 21 | 3 | 3 Definition |
| `CLT_SetTheory_Derive_Empty` | 11 | 1 | 1 Definition |
| `CLT_SetTheory_Derive_Pt` | 37 | 6 | 6 Definition |
| `CLT_SetTheory_Derive_Sep` | 15 | 1 | 1 Definition |
| `CLT_SetTheory_Derive_Graphs` | 35 | 4 | 4 Definition |
| `CLT_SetTheory_Derive_Tg` | 12 | 1 | 1 Definition |
| `CLT_SetTheory_Derive_TypeU` | 28 | 4 | 4 Definition |
| `CLT_SetModel_Ops` | 46 | 7 | 7 Definition |
| `CLT_SetTheory_Derive_Sigma` | 46 | 6 | 6 Definition |
| `CLT_SetModel_TupleTower` | 18 | 2 | 2 Definition |
| `CLT_SetTheory_Derive_Omega` | 29 | 4 | 4 Definition |
| `CLT_SetTheory_Basic` | 16 | 2 | 2 Definition |
| `CLT_SetTheory_Derive_Choice` | 11 | 1 | 1 Definition |
| `CLT_SetTheory_Derive_LfpFam` | 58 | 8 | 8 Definition |
| `CLT_SetTheory_Derive_LfpTuple` | 36 | 4 | 4 Definition |
| `CLT_SetTheory_Derive_Natrec` | 22 | 2 | 2 Definition |
| `CLT_SetTheory_Derive_Quot` | 53 | 5 | 1 Inductive, 4 Definition |
| `CLT_SetTheory_Derive_Univ` | 11 | 1 | 1 Definition |
| `CLT_Term_Const` | 26 | 4 | 4 Definition |
| `CLT_Term_Syntax` | 57 | 5 | 2 Datatype, 1 erased: auxiliary constant of the derived `Inhabited` instance, 2 Definition |
| `CLT_SetModel_Value` | 230 | 26 | 26 Definition |
| `CLT_Semantics_Interp` | 32 | 2 | 2 Definition |
| `CLT_Semantics_WellDenoted` | 46 | 1 | 1 Definition |
| `CLT_Verify_EnvPreds` | 124 | 10 | 10 Definition |
| `CLT_Verify_Level` | 13 | 1 | 1 Definition |
| `CLT_Verify_Denote_Pinned` | 90 | 5 | 5 Definition |
| `CLT_Verify_Denote_VClosed` | 31 | 2 | 2 Definition |
| `CLT_Verify_Inductives_NestedRead` | 26 | 1 | 1 Definition |
| `CLT_Verify_EnvWF` | 81 | 6 | 5 Definition, 1 predicate |
| `CLT_Model_Env_EnvModel` | 22 | 1 | 1 predicate on the data field |
| `CLT_Semantics_Sat` | 12 | 1 | 1 Definition |
| `CLT_Verify_Denote` | 121 | 5 | 5 Definition |
| `CLT_Verify_Shift` | 36 | 2 | 2 Definition |
| `CLT_Model_Currency` | 53 | 4 | 4 Definition |
| `CLT_Semantics_Tower_TowerKit` | 18 | 2 | 2 Definition |
| `CLT_SetModel_Tower` | 21 | 2 | 2 Definition |
| `CLT_Term_Subst` | 52 | 2 | 2 Definition |
| `CLT_Verify_Denote_OpenVars` | 13 | 1 | 1 Definition |
| `CLT_Verify_ProjTele` | 12 | 1 | 1 Definition |
| `CLT_Model_Env_Laws` | 599 | 28 | 24 Definition, 3 Inductive, 1 predicate |
| `CLT_Model_Rules_IORel` | 53 | 4 | 4 Definition |
| `CLT_Rules_Rel` | 471 | 16 | 1 Datatype, 1 Definition, 14 Inductive |
| `CLT_Verify_Denote_Lemmas` | 16 | 1 | 1 Inductive |
| `CLT_Verify_InferLeaves` | 11 | 1 | 1 Definition |
| `CLT_Model_Rules_Motive` | 294 | 20 | 20 Definition |
| `CLT_Model_Rules_Inputs` | 69 | 4 | 3 Definition, 1 predicate |
