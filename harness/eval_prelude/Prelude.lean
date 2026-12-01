set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Lean side of harness/eval_prelude: golden results of the REAL Lean core functions that the 41 hand-written HOL4 definitions of
    `trusted_t3/CLT3_PreludeScript.sml` transcribe.  Appended to `harness/eval_t2/Head.lean` (S-expression printers `Sx`, `L1`..`L5`) by regen.sh.

    Function arguments are DATA that both sides turn into the same function:
    * `Tbl α β` = `(tbl [(pair k v) ..] d)`: the first entry whose key equals the argument, else `d` (`Tbl.fn`; HOL: an if-chain, eval.sml `dec_fun`);
      curried functions are tables of tables;
    * three named test functions, defined here and in eval.sml: `(natrepr)` = Lean's `ToString Nat` instance / HOL `CL_Nat_repr`,
      `(id)` = Lean's `ToString String` instance / HOL `I`, `(stepfn mul bad)` = `fun b a => if a = bad then error (b + 1000*a) else ok (b*mul + a)`.
    Every expected value is computed by the Lean function named in the table of README.md, never by a re-implementation.
    The state monad is `StateT Nat (Except Nat)`, the exception monad `Except Nat` (the checker: `StateT CState (Except CheckError)`). -/
namespace EvalPrelude
open ConLeche

-- `String.intercalate.go` is private to `Init.Data.String.Defs` (module system): the real constant, by its private name
open Lean Elab Term in
elab "privConst% " m:ident n:ident : term => do
  let nm := Lean.mkPrivateNameCore m.getId n.getId
  match (← getEnv).find? nm with
  | some _ => return mkConst nm
  | none => throwError "no private constant {nm}"
def intercalateGo : String → String → List String → String := privConst% Init.Data.String.Defs String.intercalate.go
-- Lean proves the equation that `CL_Nat_log2_def` states (the definition itself is a `Nat.rec` term, overridden at run time by `lean_nat_log2`)
example : ∀ n : Nat, n.log2 = if 2 ≤ n then (n / 2).log2 + 1 else 0 := Nat.log2_def

/-! ## deterministic pseudo-random numbers (splitmix64 finalizer) -/
def mix (z : Nat) : Nat :=
  let m : Nat := 18446744073709551616
  let z := (z + 0x9e3779b97f4a7c15) % m
  let z := ((z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9) % m
  let z := ((z ^^^ (z >>> 27)) * 0x94d049bb133111eb) % m
  z ^^^ (z >>> 31)
/-- pseudo-random number below `bound`: stream `seed`, index `k` -/
def rnd (seed k bound : Nat) : Nat := mix (mix (seed + 77) + k) % bound
def rList (seed len bound : Nat) : List Nat := (List.range len).map fun i => rnd seed i bound
/-- all lists over `xs` of length ≤ n, shortest first -/
def listsUpTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 =>
    let prev := listsUpTo xs n
    prev ++ ((prev.filter (·.length == n)).flatMap fun l => xs.map fun x => x :: l)
def dedupNat (xs : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList
def indexed {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs

/-! ## functions as data -/
structure Tbl (α β : Type) where
  kvs : List (α × β)
  d : β
def Tbl.fn {α β : Type} [BEq α] (t : Tbl α β) : α → β :=
  fun a => match t.kvs.find? (fun kv => kv.1 == a) with
    | some kv => kv.2
    | none => t.d
instance {α β : Type} [Sx α] [Sx β] : Sx (Tbl α β) := ⟨fun p t => par ["tbl", sx p t.kvs, sx p t.d]⟩
/-- random table over `keys`: each key present with probability 3/4; values and default built by `val` from a random number -/
def rTbl {α β : Type} (keys : List α) (val : Nat → β) (seed : Nat) : Tbl α β :=
  let ks := (indexed keys).filter fun (i, _) => rnd seed (2 * i) 4 != 0
  ⟨ks.map fun (i, k) => (k, val (rnd seed (2 * i + 1) 4294967296)), val (rnd seed 1000001 4294967296)⟩
def rTbl2 {γ : Type} (ks1 ks2 : List Nat) (val : Nat → γ) (seed : Nat) : Tbl Nat (Tbl Nat γ) :=
  rTbl ks1 (fun r => rTbl ks2 val (seed * 7919 + r)) seed

structure StepFn where
  mul : Nat
  bad : Nat
def StepFn.fn (x : StepFn) : Nat → Nat → Except Nat Nat :=
  fun b a => if a == x.bad then .error (b + 1000 * a) else .ok (b * x.mul + a)
instance : Sx StepFn := ⟨fun p x => par ["stepfn", sx p x.mul, sx p x.bad]⟩
structure NatReprTag where
  u : Unit := ()
instance : Sx NatReprTag := ⟨fun _ _ => par ["natrepr"]⟩
structure IdTag where
  u : Unit := ()
instance : Sx IdTag := ⟨fun _ _ => par ["id"]⟩

instance {ε α : Type} [Sx ε] [Sx α] : Sx (Except ε α) := ⟨fun p r => match r with
  | .ok a => par ["ok", sx p a]
  | .error e => par ["error", sx p e]⟩
instance : Sx PUnit.{1} := ⟨fun _ _ => "unit"⟩

/-- a hash map given by its insertions, in order (HOL: `FEMPTY |+ (k1,v1) |+ ..`) -/
structure Ins (α β : Type) where
  kvs : List (α × β)
instance {α β : Type} [Sx α] [Sx β] : Sx (Ins α β) := ⟨fun p x => par ["inserts", sx p x.kvs]⟩
def Ins.map {α β : Type} [BEq α] [Hashable α] (x : Ins α β) : Std.HashMap α β :=
  x.kvs.foldl (fun m kv => m.insert kv.1 kv.2) {}

/-! ## value builders for random tables -/
def vNat (r : Nat) : Nat := r % 9
def vBool (r : Nat) : Bool := r % 3 == 0
def vPair (r : Nat) : Nat × Nat := (r % 11, r / 11 % 5)
def vOpt (r : Nat) : Option Nat := if r % 3 == 0 then none else some (r / 3 % 6)
def vOptHi (r : Nat) : Option Nat := if r % 7 == 0 then none else some (r / 7 % 6)
def vOptOpt (r : Nat) : Option (Option Nat) :=
  if r % 8 == 0 then none else if r % 8 < 4 then some none else some (some (r / 8 % 6))
def vExc (r : Nat) : Except Nat Nat := if r % 5 == 0 then .error (r / 5 % 7) else .ok (r / 5 % 7)
def vExc4 (r : Nat) : Except Nat Nat := if r % 6 == 0 then .error (r / 6 % 50) else .ok (r / 6 % 4)
def vExcU (r : Nat) : Except Nat PUnit := if r % 3 == 0 then .error (r / 3 % 50) else .ok ⟨⟩
abbrev SE := StateT Nat (Except Nat)
abbrev StR := Except Nat (Nat × Nat)
def vSt (r : Nat) : StR := if r % 7 == 0 then .error (r / 7 % 50) else .ok (r / 7 % 10, r / 70 % 4)
def vSt4 (r : Nat) : StR := if r % 7 == 0 then .error (r / 7 % 50) else .ok (r / 7 % 4, r / 28 % 4)
def vStr (r : Nat) : String := ["", "a", "bc", "0", "λ", "x y", "\"", ", "].getD (r % 8) ""

def dom3 : List Nat := [0, 1, 2]
def dom4 : List Nat := [0, 1, 2, 3]
def dom5 : List Nat := [0, 1, 2, 3, 4]
def P : Pool := {}

/-- small lists (all lists over {0,1,2} up to length 4: 121) each with `k` table seeds, plus `m` random longer lists over {0..4} -/
def listCases {τ : Type} (mk3 mk5 : Nat → τ) (k m : Nat) : List (τ × List Nat) :=
  ((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range k).map fun j => (mk3 (i * 17 + j * 1009 + 5), l)) ++
  (List.range m).map fun i => (mk5 (i + 900000), rList (i + 31) (5 + i % 8) 5)
def natLists : List (List Nat) :=
  listsUpTo dom3 4 ++ (List.range 60).map (fun i => rList (i + 500) (1 + i % 12) 7) ++
  (List.range 40).map (fun i => rList (i + 700) (1 + i % 6) (10 ^ (1 + i % 25))) ++ [[18446744073709551616], [0, 18446744073709551615, 0]]

/-! ## Nat -/
def pows (b : Nat) (ks : List Nat) : List Nat := ks.flatMap fun k => [b ^ k - 1, b ^ k, b ^ k + 1]
def reprNats : List Nat := dedupNat (
  List.range 301 ++ pows 10 ((List.range 40).map (· + 1)) ++ pows 2 [7, 8, 16, 31, 32, 33, 63, 64, 65, 127, 128, 200, 256] ++
  pows 16 [1, 2, 3, 4, 8, 16] ++ (List.range 80).map (fun i => rnd 11 i (10 ^ (1 + i % 40))) ++
  [10 ^ 100 - 1, 10 ^ 100, 2 ^ 512, 123456789012345678901234567890, 1000000007, 4294967295, 18446744073709551615])
def log2Nats : List Nat := dedupNat (
  List.range 301 ++ pows 2 ((List.range 130).map (· + 1)) ++ pows 2 [200, 255, 256, 257, 511, 512] ++ [2 ^ 1000, 2 ^ 1024 - 1, 2 ^ 1024] ++
  pows 3 [5, 20, 40, 41, 80, 81] ++ pows 10 [3, 6, 9, 19, 20, 38, 77] ++ (List.range 80).map (fun i => rnd 12 i (2 ^ (1 + i * 3))))
def digitNats : List Nat :=
  List.range 64 ++ [87, 96, 97, 100, 255, 256, 1000, 55295, 55296, 1114063, 1114111, 1114112, 4294967296, 18446744073709551616, 10 ^ 30]
def bases : List Nat := [0, 1, 2, 3, 7, 8, 10, 11, 16, 17, 36, 1000]
def digitsNs : List Nat :=
  List.range 21 ++ [31, 32, 35, 36, 37, 99, 100, 255, 256, 999, 1000, 1001, 4095, 4096, 65535, 65536, 1000000000, 4294967296,
    18446744073709551615, 18446744073709551616, 100000000000000000000, 340282366920938463463374607431768211456]
def toDigitsCases : List (Nat × Nat) :=
  bases.flatMap fun b => (digitsNs.filter fun n => b != 1 || n ≤ 40).map fun n => (b, n)
def coreCases : List (Nat × Nat × Nat × List Char) :=
  [0, 1, 2, 10, 16, 17].flatMap fun b => [0, 1, 2, 3, 4, 10, 100].flatMap fun fuel =>
    [0, 1, 5, 9, 10, 15, 16, 17, 255, 1000, 123456].flatMap fun n =>
      [[], ['x'], ['z', 'z', '9']].filterMap fun ds =>
        if (b * 7 + fuel * 3 + n + ds.length) % 3 == 0 then none else some (b, fuel, n, ds)

/-! ## Char -/
def validCp (n : Nat) : Bool := n < 0xD800 || (0xDFFF < n && n < 0x110000)
/-- every range bound in `Lean.isLetterLike`/`isSubScriptAlnum`/`isIdFirst`/`isIdRest`/`Char.is*` (and `λ Π Σ × ÷ _ ' ! ?`), surrogate and top bounds -/
def cpBounds : List Nat :=
  [0x3b1, 0x3c9, 0x3bb, 0x391, 0x3A9, 0x3A0, 0x3A3, 0x3ca, 0x3fb, 0x3dd, 0x1f00, 0x1ffe, 0x2100, 0x214f, 0x1d49c, 0x1d59f,
   0xc0, 0xff, 0xd7, 0xf7, 0x100, 0x17f, 0x2080, 0x2089, 0x2090, 0x209c, 0x1d62, 0x1d6a, 0x2c7c,
   65, 90, 97, 122, 48, 57, 95, 39, 33, 63, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 4]
/-- EVERY code point below U+2D00 and in U+1D400..U+1D7FF (all the range bounds of the seven functions lie there), ±4 around every bound and
    around the surrogate gap and the top, and every 1009th code point of the whole range -/
def cps : List Nat :=
  let around := cpBounds.flatMap fun b => (List.range 9).map fun i => b + i - 4
  let blocks := List.range 0x2d00 ++ (List.range 0x400).map (· + 0x1d400)
  let stride := (List.range 1105).map (· * 1009)
  dedupNat ((blocks ++ around ++ stride).filter validCp)
def chars : List Char := cps.map Char.ofNat

/-! ## strings, names -/
def strs : List String := ["", "a", "bc", "λβ"]
def strLists : List (List String) :=
  listsUpTo strs 3 ++ [["x y", "q\"r", "b\\s", ", ", ""], ["abc", "def", "ghi", "jkl", "mno", "pqr"], [", ", ", "], ["", "", "", ""]]
def seps : List String := ["", ", ", "; ", "λ", "ab"]
def nA : Name := .str .anonymous "a"
def nB : Name := .str .anonymous "b"
def names : List Name :=
  [.anonymous, nA, nB, .str nA "b", .num nA 3, .num nA 4, .str .anonymous "λ", .num .anonymous 0, .str .anonymous "", .str (.num nA 3) "b"]
def nameAt (i : Nat) : Name := names.getD (i % names.length) .anonymous

/-! ## the cases -/
def tSt (seed : Nat) : Tbl Nat (Tbl Nat StR) := rTbl2 dom4 dom4 vSt seed
def tFold (seed : Nat) : Tbl Nat (Tbl Nat (Except Nat Nat)) := rTbl2 dom4 dom5 vExc4 seed
def cBind : String :=
  "CL_StateT_bind:(num -> (num, num # num) CL_Except) -> (num -> num -> (num, num # num) CL_Except) -> num -> (num, num # num) CL_Except"
def cModifyGet : String := "CL_StateT_modifyGet:(num -> num # num) -> num -> (num, num # num) CL_Except"
def cForM : String := "CL_List_forM_exc:num list -> (num -> (num, unit) CL_Except) -> (num, unit) CL_Except"
def cToStringS : String := "CL_List_toString:(CL_Char list -> CL_Char list) -> CL_Char list list -> CL_Char list"
def cGetDName : String := "CL_HashMap_getD:(CL_Name |-> CL_Name list) -> CL_Name -> CL_Name list -> CL_Name list"
def cEraseName : String := "CL_List_eraseDups:CL_Name list -> CL_Name list"
def excs : List (Except Nat Nat) := [.error 0, .error 7, .ok 0, .ok 1, .ok 2, .ok 3, .ok 5, .ok 6]
def smallNats : List Nat := [0, 1, 2, 5, 9, 100, 18446744073709551616, 3]
def stateNats : List Nat := [0, 1, 2, 3, 7, 50, 100000000000000000000, 4]
def insCases : List (Ins Nat Nat × Nat × Nat) :=
  (List.range 70).flatMap fun i =>
    let big := if i % 5 == 4 then 18446744073709551616 else 0
    let m : Ins Nat Nat := ⟨(List.range (i % 10)).map fun j => (rnd (i + 40) (2 * j) 6 + big, rnd (i + 40) (2 * j + 1) 100)⟩
    (List.range 7).map fun k => (m, k + big, if (i + k) % 2 == 0 then 0 else 99)
def insNameCases : List (Ins Name (List Name) × Name × List Name) :=
  (List.range 30).flatMap fun i =>
    let m : Ins Name (List Name) :=
      ⟨(List.range (i % 7)).map fun j => (nameAt (rnd (i + 60) (2 * j) 10), (rList (i * 31 + j) (rnd (i + 60) (2 * j + 1) 3) 10).map nameAt)⟩
    (List.range 5).map fun k => (m, nameAt (i + 2 * k), if k % 2 == 0 then [] else [nB])

def allLines : Lines := Id.run do
  let mut L : Lines := #[]
  -- ---------- Except ----------
  L := L ++ L2 P "CL_Except_bind" (fun (ma : Except Nat Nat) (t : Tbl Nat (Except Nat Nat)) => (bind ma t.fn : Except Nat Nat))
    (cross excs ((List.range 40).map fun i => rTbl [0, 1, 2, 3, 5] vExc (i + 100)))
  L := L ++ L2 P "CL_Except_map" (fun (t : Tbl Nat Nat) (ma : Except Nat Nat) => Except.map t.fn ma)
    (cross ((List.range 40).map fun i => rTbl [0, 1, 2, 3, 5] vNat (i + 200)) excs)
  L := L ++ L1 P "CL_Except_isOk" (fun (ma : Except Nat Nat) => ma.isOk)
    ((List.range 20).flatMap fun n => [Except.ok n, Except.error n])
  -- ---------- StateT Nat (Except Nat) ----------
  L := L ++ L3 P cBind
    (fun (x : Tbl Nat StR) (f : Tbl Nat (Tbl Nat StR)) (s : Nat) =>
      (bind (m := SE) (x.fn : SE Nat) (fun a => ((f.fn a).fn : SE Nat))) s)
    ((List.range 100).flatMap fun i => dom4.map fun s => (rTbl dom4 vSt4 (i + 300), tSt (i + 400), s))
  L := L ++ L2 P "CL_StateT_pure" (fun (a s : Nat) => (pure a : SE Nat) s) (cross smallNats stateNats)
  L := L ++ L2 P "CL_StateT_throw" (fun (e s : Nat) => (throw e : SE Nat) s) (cross smallNats stateNats)
  L := L ++ L1 P "CL_StateT_get" (fun (s : Nat) => (get : SE Nat) s) (List.range 30 ++ stateNats ++ [18446744073709551615, 4294967296])
  L := L ++ L2 P cModifyGet (fun (t : Tbl Nat (Nat × Nat)) (s : Nat) => (modifyGet t.fn : SE Nat) s)
    (cross ((List.range 50).map fun i => rTbl dom5 vPair (i + 500)) [0, 1, 2, 3, 4, 9])
  L := L ++ L2 P "CL_StateT_modify" (fun (t : Tbl Nat Nat) (s : Nat) => (modify t.fn : SE PUnit) s)
    (cross ((List.range 50).map fun i => rTbl dom5 vNat (i + 600)) [0, 1, 2, 3, 4, 9])
  -- ---------- monadic list functions ----------
  L := L ++ L2 P "CL_List_mapM_opt" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.mapM (m := Option) t.fn l)
    (listCases (rTbl dom3 vOpt) (rTbl dom5 vOptHi) 3 60)
  L := L ++ L3 P "CL_List_mapM_st"
    (fun (t : Tbl Nat (Tbl Nat StR)) (l : List Nat) (s : Nat) => (List.mapM (m := SE) (fun a => ((t.fn a).fn : SE Nat)) l) s)
    (((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range 3).map fun j => (tSt (i * 13 + j * 977 + 1000), l, (i + j) % 4)) ++
     (List.range 60).map fun i => (tSt (i + 5000), rList (i + 61) (5 + i % 6) 4, i % 4))
  L := L ++ L2 P cForM (fun (l : List Nat) (t : Tbl Nat (Except Nat PUnit)) => List.forM (m := Except Nat) l t.fn)
    ((listCases (rTbl dom3 vExcU) (rTbl dom5 vExcU) 3 60).map fun (t, l) => (l, t))
  L := L ++ L2 P "CL_List_filterMapM_opt" (fun (t : Tbl Nat (Option (Option Nat))) (l : List Nat) => List.filterMapM (m := Option) t.fn l)
    (listCases (rTbl dom3 vOptOpt) (rTbl dom5 vOptOpt) 3 60)
  L := L ++ L3 P "CL_List_foldlM_exc"
    (fun (t : Tbl Nat (Tbl Nat (Except Nat Nat))) (init : Nat) (l : List Nat) =>
      Array.foldlM (m := Except Nat) (fun b a => (t.fn b).fn a) init l.toArray)
    (((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range 2).map fun j => (tFold (i * 11 + j * 991 + 7000), (i + j) % 4, l)) ++
     (List.range 60).map fun i => (tFold (i + 8000), i % 4, rList (i + 71) (5 + i % 8) 5))
  L := L ++ L3 P "CL_List_foldlM_exc"
    (fun (f : StepFn) (init : Nat) (l : List Nat) => Array.foldlM (m := Except Nat) f.fn init l.toArray)
    ((List.range 120).map fun i =>
      (StepFn.mk [10, 2, 0, 1, 7][i % 5]! [11, 3, 0, 5][i % 4]!, [0, 1, 5][i % 3]!, rList (i + 81) (i % 13 + (if i % 10 == 9 then 40 else 0)) 10))
  -- ---------- list functions ----------
  L := L ++ L2 P "CL_List_filterMap" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.filterMap t.fn l)
    (listCases (rTbl dom3 vOpt) (rTbl dom5 vOpt) 3 60)
  L := L ++ L2 P "CL_List_findSomeQ" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.findSome? t.fn l)
    (listCases (rTbl dom3 (fun r => if r % 3 != 0 then none else some (r / 3 % 60))) (rTbl dom5 (fun r => if r % 5 != 0 then none else some (r / 5 % 60))) 3 60)
  let pcases := listCases (rTbl dom3 vBool) (rTbl dom5 (fun r => r % 6 == 0)) 3 60
  L := L ++ L2 P "CL_List_findIdxQ" (fun (t : Tbl Nat Bool) (l : List Nat) => List.findIdx? t.fn l) pcases
  L := L ++ L3 P "CL_List_findIdxQ_go" (fun (t : Tbl Nat Bool) (l : List Nat) (i : Nat) => List.findIdx?.go t.fn l i)
    ((indexed pcases).map fun (i, (t, l)) => (t, l, [0, 1, 5, 1000, 18446744073709551615][i % 5]!))
  L := L ++ L1 P "CL_List_getLastQ" (fun (l : List Nat) => l.getLast?) natLists
  L := L ++ L1 P "CL_List_headQ" (fun (l : List Nat) => l.head?) natLists
  L := L ++ L2 P "CL_List_headD" (fun (l : List Nat) (d : Nat) => l.headD d) ((indexed natLists).map fun (i, l) => (l, [0, 7, 99][i % 3]!))
  L := L ++ L2 P "CL_List_zipIdx" (fun (l : List Nat) (n : Nat) => l.zipIdx n) ((indexed natLists).flatMap fun (i, l) => [(l, 0), (l, [1, 5, 100, 18446744073709551615][i % 4]!)])
  L := L ++ L1 P "CL_List_eraseDups" (fun (l : List Nat) => l.eraseDups)
    (listsUpTo dom3 5 ++ (List.range 60).map (fun i => rList (i + 900) (1 + i % 14) (2 + i % 5)))
  L := L ++ L1 P cEraseName (fun (l : List Name) => l.eraseDups)
    ((listsUpTo [nA, nB, .num nA 3] 3) ++ (List.range 40).map (fun i => (rList (i + 950) (1 + i % 9) 10).map nameAt))
  L := L ++ L2 P "CL_List_eraseDups_loop" (fun (l bs : List Nat) => List.eraseDupsBy.loop (· == ·) l bs)
    (cross (listsUpTo dom3 3 ++ (List.range 20).map (fun i => rList (i + 980) (4 + i % 6) 4)) [[], [0], [1, 0], [2, 2], [5], [0, 1, 2], [3, 1]])
  -- ---------- Std.HashMap.getD ----------
  L := L ++ L3 P "CL_HashMap_getD" (fun (m : Ins Nat Nat) (k d : Nat) => m.map.getD k d) insCases
  L := L ++ L3 P cGetDName
    (fun (m : Ins Name (List Name)) (k : Name) (d : List Name) =>
      ((m.kvs.foldl (fun mm kv => mm.insert kv.1 kv.2.toArray) ({} : Std.HashMap Name (Array Name))).getD k d.toArray).toList)
    insNameCases
  -- ---------- Nat ----------
  L := L ++ L1 P "CL_Nat_log2" Nat.log2 log2Nats
  L := L ++ L1 P "CL_Nat_digitChar" Nat.digitChar digitNats
  L := L ++ L4 P "CL_Nat_toDigitsCore" Nat.toDigitsCore coreCases
  L := L ++ L2 P "CL_Nat_toDigits" Nat.toDigits toDigitsCases
  L := L ++ L1 P "CL_Nat_repr" Nat.repr reprNats
  -- ---------- strings ----------
  L := L ++ L1 P "CL_Bool_toString" (fun (b : Bool) => toString b) [true, false]
  L := L ++ L2 P "CL_String_intercalate" String.intercalate (cross seps strLists)
  L := L ++ L3 P "CL_String_intercalate_go" intercalateGo
    (cross3 ["", "A", "aλc"] [", ", "", "λ"] ((listsUpTo strs 2) ++ [["x y", "q\"r", "b\\s", ", ", ""], ["abc", "def", "ghi", "jkl"], ["", "", ""]]))
  L := L ++ L2 P "CL_List_toString" (fun (_ : NatReprTag) (l : List Nat) => toString l) (natLists.map fun l => (({} : NatReprTag), l))
  L := L ++ L2 P "CL_List_toString" (fun (t : Tbl Nat String) (l : List Nat) => @List.toString Nat ⟨t.fn⟩ l)
    (listCases (rTbl dom3 vStr) (rTbl dom5 vStr) 1 40)
  L := L ++ L2 P cToStringS (fun (_ : IdTag) (l : List String) => toString l) (strLists.map fun l => (({} : IdTag), l))
  -- ---------- Char ----------
  L := L ++ L1 P "CL_Char_isAlpha" Char.isAlpha chars
  L := L ++ L1 P "CL_Char_isAlphanum" Char.isAlphanum chars
  L := L ++ L1 P "CL_Char_toUpper" Char.toUpper chars
  L := L ++ L1 P "CL_Lean_isLetterLike" Lean.isLetterLike chars
  L := L ++ L1 P "CL_Lean_isSubScriptAlnum" Lean.isSubScriptAlnum chars
  L := L ++ L1 P "CL_Lean_isIdFirst" Lean.isIdFirst chars
  L := L ++ L1 P "CL_Lean_isIdRest" Lean.isIdRest chars
  return L

/-! ## Lean-side cross-checks: the function recorded above against a second Lean route to it (the class method / the definition it is
    stated by / its auxiliary function).  (name, number compared, number that differ); all must be 0. -/
def xc {α : Type} (name : String) (xs : List α) (ok : α → Bool) : String × Nat × Nat :=
  (name, xs.length, (xs.filter fun x => !ok x).length)
def eqE {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false
/-- the region of code points that are ALL golden inputs of the seven Char functions: [0, 0x2D00) ∪ [0x1D400, 0x1D800) -/
def inRegion (n : Nat) : Bool := n < 0x2d00 || (0x1d400 ≤ n && n < 0x1d800)
/-- (scalar values outside the region, how many of them satisfy `f`) -/
def outsideCheck (name : String) (f : Char → Bool) : String × Nat × Nat := Id.run do
  let mut total := 0
  let mut bad := 0
  for n in [0:0x110000] do
    if validCp n && !inRegion n then
      total := total + 1
      if f (Char.ofNat n) then bad := bad + 1
  return ("∀ scalar c outside [0,0x2D00) ∪ [0x1D400,0x1D800): ¬ " ++ name, total, bad)
def xchecks : List (String × Nat × Nat) :=
  let tE := (List.range 40).map fun i => rTbl [0, 1, 2, 3, 5] vExc (i + 100)
  let tN := (List.range 40).map fun i => rTbl [0, 1, 2, 3, 5] vNat (i + 200)
  let stc := (List.range 100).flatMap fun i => dom4.map fun s => (rTbl dom4 vSt4 (i + 300), tSt (i + 400), s)
  let fc := ((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range 2).map fun j => (tFold (i * 11 + j * 991 + 7000), (i + j) % 4, l))
  [ xc "bind (Except) = Except.bind" (cross excs tE) (fun (ma, t) => eqE (bind ma t.fn) (Except.bind ma t.fn)),
    xc "Functor.map (Except) = Except.map" (cross tN excs) (fun (t, ma) => eqE (t.fn <$> ma) (Except.map t.fn ma)),
    xc "Except.isOk = Except.toBool" excs (fun ma => ma.isOk == ma.toBool),
    xc "bind (StateT) = StateT.bind" stc (fun (x, f, s) =>
      eqE ((bind (m := SE) (x.fn : SE Nat) (fun a => ((f.fn a).fn : SE Nat))) s) ((StateT.bind (m := Except Nat) (x.fn : SE Nat) (fun a => ((f.fn a).fn : SE Nat))) s)),
    xc "pure (StateT) = StateT.pure" (cross smallNats stateNats) (fun (a, s) => eqE ((pure a : SE Nat) s) ((StateT.pure a : SE Nat) s)),
    xc "throw (StateT) = StateT.lift (throw e)" (cross smallNats stateNats) (fun (e, s) => eqE ((throw e : SE Nat) s) ((StateT.lift (Except.error e : Except Nat Nat) : SE Nat) s)),
    xc "get (StateT) = StateT.get" stateNats (fun s => eqE ((get : SE Nat) s) ((StateT.get : SE Nat) s)),
    xc "Array.foldlM = List.foldlM" fc (fun (t, init, l) =>
      eqE (Array.foldlM (m := Except Nat) (fun b a => (t.fn b).fn a) init l.toArray) (List.foldlM (m := Except Nat) (fun b a => (t.fn b).fn a) init l)),
    xc "Nat.repr = toString" reprNats (fun n => Nat.repr n == toString n),
    xc "Nat.repr = String.ofList (Nat.toDigits 10 n)" reprNats (fun n => Nat.repr n == String.ofList (Nat.toDigits 10 n)),
    xc "Nat.toDigits b n = Nat.toDigitsCore b (n+1) n []" toDigitsCases (fun (b, n) => Nat.toDigits b n == Nat.toDigitsCore b (n + 1) n []),
    xc "List.eraseDups = List.eraseDupsBy.loop (· == ·) l []" natLists (fun l => l.eraseDups == List.eraseDupsBy.loop (· == ·) l []),
    xc "List.findIdx? = List.findIdx?.go p l 0" natLists (fun l => l.findIdx? (· == 2) == List.findIdx?.go (· == 2) l 0),
    xc "List.zipIdx l = List.zipIdx l 0" natLists (fun l => l.zipIdx == l.zipIdx 0),
    xc "String.intercalate s (a :: as) = String.intercalate.go a s as" (cross seps strLists) (fun (s, l) =>
      match l with
      | [] => true
      | a :: as => String.intercalate s l == intercalateGo a s as),
    xc "Nat.log2 n = if 2 ≤ n then Nat.log2 (n / 2) + 1 else 0   (Nat.log2_def, one step, run-time function)" log2Nats
      (fun n => Nat.log2 n == (if 2 ≤ n then Nat.log2 (n / 2) + 1 else 0)),
    xc "n = 0 ∨ 2 ^ Nat.log2 n ≤ n < 2 ^ (Nat.log2 n + 1)" log2Nats (fun n => n == 0 || (2 ^ Nat.log2 n ≤ n && n < 2 ^ (Nat.log2 n + 1))),
    xc "Char.isAlpha = isUpper || isLower" chars (fun c => c.isAlpha == (c.isUpper || c.isLower)),
    xc "Char.isAlphanum = isAlpha || isDigit" chars (fun c => c.isAlphanum == (c.isAlpha || c.isDigit)),
    -- EVERY scalar value outside the region whose code points are all in the golden files: the seven Char functions are trivial there
    -- (eval.sml proves the same statement about the HOL definitions: REGION lines), so the golden files decide all 1,112,064 scalar values
    outsideCheck "Char.isAlpha" Char.isAlpha,
    outsideCheck "Char.isAlphanum" Char.isAlphanum,
    outsideCheck "Char.toUpper c ≠ c" (fun c => c.toUpper != c),
    outsideCheck "Lean.isLetterLike" Lean.isLetterLike,
    outsideCheck "Lean.isSubScriptAlnum" Lean.isSubScriptAlnum,
    outsideCheck "Lean.isIdFirst" Lean.isIdFirst,
    outsideCheck "Lean.isIdRest" Lean.isIdRest,
    xc "every code point of the region is a golden input" [()] (fun _ =>
      let s : Std.HashSet Nat := cps.foldl (fun s n => s.insert n) {}
      (List.range 0x110000).all fun n => !(validCp n && inRegion n) || s.contains n) ]

end EvalPrelude

def main (args : List String) : IO UInt32 := do
  let dir := args.getD 0 "golden"
  IO.FS.createDirAll dir
  let ls := EvalPrelude.allLines
  let mut byFn : Std.HashMap String (Array String) := {}
  let mut order : Array String := #[]
  for l in ls do
    let base := (l.fn.splitOn ":").head!
    let line := "\t".intercalate (l.fn :: l.args ++ [l.res])
    match byFn.get? base with
    | none =>
      byFn := byFn.insert base #[line]
      order := order.push base
    | some a => byFn := byFn.insert base (a.push line)
  for fn in order do
    IO.FS.writeFile (dir ++ "/" ++ fn ++ ".tsv") ("\n".intercalate ((byFn.get? fn).getD #[]).toList ++ "\n")
  let xs := EvalPrelude.xchecks
  let bad := (xs.filter fun x => x.2.2 != 0).length
  IO.FS.writeFile (dir ++ "/LEAN_CROSSCHECKS.txt")
    ("\n".intercalate (xs.map fun (n, k, b) => s!"{n}\tcompared={k}\tdiffer={b}") ++ "\n")
  for (n, k, b) in xs do
    IO.println s!"crosscheck {n}: compared={k} differ={b}"
  IO.println s!"functions={order.size} cases={ls.size} crosschecks_failed={bad}"
  return (if bad == 0 then 0 else 1)
