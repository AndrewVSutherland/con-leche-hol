#!/usr/bin/env python3
"""Print the table of the 41 definitions (README.md / report) from last_rows.tsv (a copy of out/rows.tsv, written by run.sh).
usage: python3 table.py [rows.tsv]      In the type column: Except = CL_Except, Char = CL_Char, String = CL_Char list (= CL_String)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
T = [  # HOL constant, HOL type (most general), Lean function = the oracle called in Prelude.lean, instantiation in the checker (uses in trusted_t3)
 ("CL_Except_bind", "(e,a) Except -> (a -> (e,b) Except) -> (e,b) Except", "`Bind.bind` at `Except Nat` (= `Except.bind`)", "`Except (CheckError × Nat)`, `checkDeclsWith` (1)"),
 ("CL_Except_map", "(a -> b) -> (e,a) Except -> (e,b) Except", "`Except.map`", "`Except CheckError`, BlockShape (1)"),
 ("CL_Except_isOk", "(e,a) Except -> bool", "`Except.isOk` (= `Except.toBool`)", "the top statement `model_exists` (0 in definitions)"),
 ("CL_StateT_bind", "(s -> (e, a # s') Except) -> (a -> s' -> (e,r) Except) -> s -> (e,r) Except", "`Bind.bind` at `StateT Nat (Except Nat)` (= `StateT.bind`)", "`CheckCM = StateT CState (Except CheckError)` (1045)"),
 ("CL_StateT_pure", "a -> s -> (e, a # s) Except", "`Pure.pure` at `StateT Nat (Except Nat)`", "`CheckCM` (788)"),
 ("CL_StateT_throw", "e -> s -> (e, a # s) Except", "`MonadExcept.throw` at `StateT Nat (Except Nat)` (`StateT.lift ∘ throwThe ε`)", "`CheckCM` (253)"),
 ("CL_StateT_get", "s -> (e, s # s) Except", "`MonadState.get` at `StateT Nat (Except Nat)`", "`CheckCM` (4)"),
 ("CL_StateT_modifyGet", "(s -> r) -> s -> (e,r) Except", "`MonadState.modifyGet` at `StateT Nat (Except Nat)`", "`CheckCM` (6)"),
 ("CL_StateT_modify", "(s -> s') -> s -> (e, unit # s') Except", "`modify` at `StateT Nat (Except Nat)`", "`CheckCM` (8)"),
 ("CL_List_mapM_opt", "(a -> b option) -> a list -> b list option", "`List.mapM` at `Option`", "`Option` (4)"),
 ("CL_List_mapM_st", "(a -> s -> (e, b # s) Except) -> a list -> s -> (e, b list # s) Except", "`List.mapM` at `StateT Nat (Except Nat)`", "`CheckCM` (2)"),
 ("CL_List_forM_exc", "a list -> (a -> (e,c) Except) -> (e,unit) Except", "`List.forM` at `Except Nat` (HOL instance c := unit)", "`Except CheckError`, IotaReadC (2)"),
 ("CL_List_filterMapM_opt", "(a -> b option option) -> a list -> b list option", "`List.filterMapM` at `Option`", "`Option`, IndRec (1)"),
 ("CL_List_foldlM_exc", "(b -> a -> (e,b) Except) -> b -> a list -> (e,b) Except", "`Array.foldlM` at `Except Nat` (default start 0, stop size; on `l.toArray`)", "`Except (CheckError × Nat)`, the declaration fold of `checkDeclsWith` (1)"),
 ("CL_List_filterMap", "(a -> b option) -> a list -> b list", "`List.filterMap`", "(6)"),
 ("CL_List_findSomeQ", "(a -> b option) -> a list -> b option", "`List.findSome?`", "(1)"),
 ("CL_List_findIdxQ_go", "(a -> bool) -> a list -> num -> num option", "`List.findIdx?.go`", "auxiliary of `findIdx?` (0)"),
 ("CL_List_findIdxQ", "(a -> bool) -> a list -> num option", "`List.findIdx?`", "(7)"),
 ("CL_List_getLastQ", "a list -> a option", "`List.getLast?`", "(3)"),
 ("CL_List_headQ", "a list -> a option", "`List.head?`", "(9)"),
 ("CL_List_headD", "a list -> a -> a", "`List.headD`", "(1)"),
 ("CL_List_zipIdx", "a list -> num -> (a # num) list", "`List.zipIdx l n`", "start 0 (2)"),
 ("CL_List_eraseDups_loop", "a list -> a list -> a list", "`List.eraseDupsBy.loop (· == ·)`", "auxiliary of `eraseDups` (0)"),
 ("CL_List_eraseDups", "a list -> a list", "`List.eraseDups` at `Nat` and at `ConLeche.Name`", "`Name` (`nestFrameMates`) (1)"),
 ("CL_HashMap_getD", "(k |-> v) -> k -> v -> v", "`Std.HashMap.getD` at `HashMap Nat Nat` and `HashMap Name (Array Name)`", "`HashMap Name (Array Name)`, Justify (2)"),
 ("CL_Nat_log2", "num -> num", "`Nat.log2` (run time: `lean_nat_log2`)", "`natSizeBytes` (1)"),
 ("CL_Nat_digitChar", "num -> Char", "`Nat.digitChar`", "auxiliary (0)"),
 ("CL_Nat_toDigitsCore", "num -> num -> num -> String -> String", "`Nat.toDigitsCore`", "auxiliary (0)"),
 ("CL_Nat_toDigits", "num -> num -> String", "`Nat.toDigits`", "base 16, `Display.codeEscape` (1)"),
 ("CL_Nat_repr", "num -> String", "`Nat.repr` (run time: `Nat.reprFast`)", "`toString (n : Nat)` (20)"),
 ("CL_Bool_toString", "bool -> String", "`toString (b : Bool)` (`instToStringBool`)", "(1)"),
 ("CL_String_intercalate_go", "String -> String -> String list -> String", "`String.intercalate.go` (private constant of `Init.Data.String.Defs`)", "auxiliary (0)"),
 ("CL_String_intercalate", "String -> String list -> String", "`String.intercalate`", "(1)"),
 ("CL_List_toString", "(a -> String) -> a list -> String", "`List.toString` with the instances `ToString Nat`, `ToString String` and table-defined `ToString Nat`", "`ToString Name` (`Name.render`) (4)"),
 ("CL_Char_isAlpha", "Char -> bool", "`Char.isAlpha`", "auxiliary of `isIdFirst` (0)"),
 ("CL_Char_isAlphanum", "Char -> bool", "`Char.isAlphanum`", "auxiliary of `isIdRest` (0)"),
 ("CL_Char_toUpper", "Char -> Char", "`Char.toUpper`", "`Display.codeEscape` (1)"),
 ("CL_Lean_isLetterLike", "Char -> bool", "`Lean.isLetterLike`", "auxiliary (0)"),
 ("CL_Lean_isSubScriptAlnum", "Char -> bool", "`Lean.isSubScriptAlnum`", "auxiliary (0)"),
 ("CL_Lean_isIdFirst", "Char -> bool", "`Lean.isIdFirst`", "Kernel/Name (1)"),
 ("CL_Lean_isIdRest", "Char -> bool", "`Lean.isIdRest`", "Kernel/Name (1)"),
]
rows = {}
f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "last_rows.tsv")
for l in open(f):
    x = l.rstrip("\n").split("\t")
    rows[x[1]] = (int(x[2]), int(x[3]))
print("| # | HOL constant | HOL type | Lean function (oracle) | in the checker (uses in trusted_t3) | cases | mismatches |")
print("|---|---|---|---|---|---|---|")
n = m = 0
for i, (c, ty, lean, chk) in enumerate(T):
    k, b = rows.get(c, (0, 0)); n += k; m += b
    print("| %d | `%s` | `%s` | %s | %s | %d | %d |" % (i + 1, c, ty, lean, chk, k, b))
print("| | **total** | | | | **%d** | **%d** |" % (n, m))
