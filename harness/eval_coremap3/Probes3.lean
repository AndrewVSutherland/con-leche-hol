set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Lean side of harness/eval_coremap3: probes of the Lean-core -> HOL entries that `harness/t3/coremap3.py` adds for tier T3.
    Appended to `Imports.lean` and `harness/eval_t2/Head.lean` (S-expression printers `Sx`, case builders `L0`..`L5`) by regen.sh.

    One golden file per row of `templates.tsv` (probe id = `<Lean constant>` or `<Lean constant>@<instance>`); a line is
        id TAB arg .. TAB arg TAB <result of the REAL Lean core function on these arguments>
    The HOL side substitutes the arguments for the placeholders of the row's template (the HOL term the table produces for that
    entry) and evaluates it.  Every expected value below is computed by the Lean function named by the id, at the instance named by
    the id; nothing is re-implemented.  `Array α` values travel as lists (`l.toArray` here, a HOL list there), strings as strings,
    hash containers as the list of their insertions (`Ins`), functions as tables (`Tbl`), as in harness/eval_prelude.
    The state monad is `StateT Nat (Except Nat)`, the exception monad `Except Nat` (the checker: `StateT CState (Except CheckError)`). -/
namespace EvalCoremap3
open ConLeche

/-! ## helpers (as harness/eval_prelude/Prelude.lean) -/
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
def indexed {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs
def dedupNat (xs : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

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
def rTbl2 {κ γ : Type} (ks1 : List Nat) (ks2 : List κ) (val : Nat → γ) (seed : Nat) : Tbl Nat (Tbl κ γ) :=
  rTbl ks1 (fun r => rTbl ks2 val (seed * 7919 + r)) seed

instance {ε α : Type} [Sx ε] [Sx α] : Sx (Except ε α) := ⟨fun p r => match r with
  | .ok a => par ["ok", sx p a]
  | .error e => par ["error", sx p e]⟩
instance : Sx PUnit.{1} := ⟨fun _ _ => "unit"⟩
instance {α β : Type} [Sx α] [Sx β] : Sx (α ⊕ β) := ⟨fun p x => match x with
  | .inl a => par ["inl", sx p a]
  | .inr b => par ["inr", sx p b]⟩
instance : Sx NestKey := ⟨fun p k => par ["rec", sx p k.cname, sx p k.lvls, sx p k.ds]⟩

/-- a hash map given by its insertions, in order (HOL: `FEMPTY |+ (k1,v1) |+ ..`, the encoding of `Std.HashMap.insert` in coremap.py) -/
structure Ins (α β : Type) where
  kvs : List (α × β)
instance {α β : Type} [Sx α] [Sx β] : Sx (Ins α β) := ⟨fun p x => par ["inserts", sx p x.kvs]⟩
def Ins.map {α β : Type} [BEq α] [Hashable α] (x : Ins α β) : Std.HashMap α β :=
  x.kvs.foldl (fun m kv => m.insert kv.1 kv.2) {}
/-- a hash set given by its insertions, in order (HOL: `FEMPTY |+ (k1,()) |+ ..`, the encoding of `Std.HashSet.insert` in coremap3.py) -/
def Ins.set {α : Type} [BEq α] [Hashable α] (x : Ins α Unit) : Std.HashSet α :=
  x.kvs.foldl (fun s kv => s.insert kv.1) {}
def insOf {α : Type} (ks : List α) : Ins α Unit := ⟨ks.map fun k => (k, ())⟩
/-- a hash set printed as the map of its elements to `unit`, sorted by the text of the element (the grammar of `Sx (Std.HashMap ..)`) -/
instance {α : Type} [Sx α] [BEq α] [Hashable α] : Sx (Std.HashSet α) :=
  ⟨fun p m => par ["map", lst ((m.toList.map fun k => (sx {} k, sx p k)).toArray.qsort (fun a b => a.1 < b.1) |>.toList.map fun (_, k) => par ["pair", k, "unit"])]⟩

def P : Pool := {}
def dom3 : List Nat := [0, 1, 2]
def dom4 : List Nat := [0, 1, 2, 3]
def dom5 : List Nat := [0, 1, 2, 3, 4]
def big : Nat := 18446744073709551616
def vNat (r : Nat) : Nat := r % 9
def vBool (r : Nat) : Bool := r % 3 == 0
def vPair (r : Nat) : Nat × Nat := (r % 11, r / 11 % 5)
def vOpt (r : Nat) : Option Nat := if r % 3 == 0 then none else some (r / 3 % 6)
def vOptOpt (r : Nat) : Option (Option Nat) :=
  if r % 8 == 0 then none else if r % 8 < 4 then some none else some (some (r / 8 % 6))
def vExc (r : Nat) : Except Nat Nat := if r % 5 == 0 then .error (r / 5 % 7) else .ok (r / 5 % 7)
def vExc4 (r : Nat) : Except Nat Nat := if r % 6 == 0 then .error (r / 6 % 50) else .ok (r / 6 % 4)
def vExcU (r : Nat) : Except Nat PUnit := if r % 3 == 0 then .error (r / 3 % 50) else .ok ⟨⟩
def vList (r : Nat) : List Nat := (List.range (r % 4)).map fun i => (r / 4 + i * 7) % 10
abbrev SE := StateT Nat (Except Nat)
abbrev StR := Except Nat (Nat × Nat)
def vSt4 (r : Nat) : StR := if r % 7 == 0 then .error (r / 7 % 50) else .ok (r / 7 % 4, r / 28 % 4)

/-- small lists (all lists over {0,1,2} up to length 4: 121) each with `k` table seeds, plus `m` random longer lists over {0..4} -/
def listCases {τ : Type} (mk3 mk5 : Nat → τ) (k m : Nat) : List (τ × List Nat) :=
  ((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range k).map fun j => (mk3 (i * 17 + j * 1009 + 5), l)) ++
  (List.range m).map fun i => (mk5 (i + 900000), rList (i + 31) (5 + i % 8) 5)
def natLists : List (List Nat) :=
  listsUpTo dom3 4 ++ (List.range 60).map (fun i => rList (i + 500) (1 + i % 12) 7) ++
  (List.range 40).map (fun i => rList (i + 700) (1 + i % 6) (10 ^ (1 + i % 25))) ++ [[big], [0, big - 1, 0]]
/-- lists of length 0..7 for the index probes: all lists over {0,1,2} up to length 3, and some longer ones with distinct elements -/
def idxLists : List (List Nat) :=
  listsUpTo dom3 3 ++ [[10, 11, 12, 13], [10, 11, 12, 13, 14], [5, 5, 5, 5, 5, 5], [20, 21, 22, 23, 24, 25, 26], [big, 0, big + 1]]
/-- indices: every position, the length, beyond it, and values at and above 2^32 and 2^64 (a scalar/bignum boundary in Lean's runtime) -/
def idxFor (len : Nat) : List Nat :=
  List.range (len + 3) ++ [len + 100, 4294967295, 4294967296, big - 1, big, big + 1, big + len, 2 * big]

/-! ## characters, strings, names, expressions -/
def validCp (n : Nat) : Bool := n < 0xD800 || (0xDFFF < n && n < 0x110000)
/-- arguments of `Char.ofNat`: every value below 0x300, ±6 around the surrogate gap, the top of the code space, 2^31, 2^32 and 2^64
    (also 2^32 + k and 2^64 + k for valid k: a translation that truncates to 32 or 64 bits would give a character), and a stride -/
def ofNatArgs : List Nat :=
  let around (b : Nat) : List Nat := (List.range 13).map fun i => b + i - 6
  dedupNat (List.range 0x300 ++ around 0xD800 ++ around 0xDFFF ++ around 0xE000 ++ around 0xFFFF ++ around 0x10000 ++ around 0x10FFFF ++
    around 0x110000 ++ around 0x7FFFFFFF ++ around 0x80000000 ++ around 4294967296 ++ around (4294967296 + 0xD800) ++ around big ++
    [4294967296 + 65, 4294967296 + 0x10FFFF, big + 65, big + 955, 2 * big, 10 ^ 30, 0xD900, 0xDBFF, 0xDC00, 0xDFFE, 0x1FFFFF, 0x200000,
     0xFFFFFF, 0x1000000, 0xFFFFFFFE] ++ (List.range 280).map (· * 4099))
/-- valid code points: ASCII, Latin-1, the bounds of `Display.unsafeChar`'s ranges (±1), the bounds of the surrogate gap and of the code space -/
def cps : List Nat :=
  let bounds := [0x20, 0x7F, 0xA0, 0xAD, 0x600, 0x605, 0x61C, 0x6DD, 0x70F, 0x890, 0x891, 0x8E2, 0x1680, 0x180E, 0x2000, 0x200F, 0x2028,
    0x202F, 0x205F, 0x2064, 0x2066, 0x206F, 0x3000, 0xFEFF, 0xFFF9, 0xFFFB, 0x110BD, 0x110CD, 0x13430, 0x1343F, 0x1BCA0, 0x1BCA3,
    0x1D173, 0x1D17A, 0xE0001, 0xE0020, 0xE007F, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x3BB, 0xAB, 0xBB, 0x2081, 0x1D538, 0x800, 0x7FF]
  dedupNat ((List.range 0x180 ++ bounds.flatMap (fun b => [b - 1, b, b + 1]) ++ (List.range 120).map (· * 9281)).filter validCp)
def chars : List Char := cps.map Char.ofNat
def mkStr (l : List Nat) : String := String.ofList (l.map Char.ofNat)
/-- strings: empty, ASCII, 2-, 3- and 4-byte characters, a NUL, shared prefixes, a string longer than `Display.maxLen` -/
def strs : List String :=
  ["", "a", "ax", "ax_1_2", "axe", "b", "ab", "abc", "abd", "a b", "A", "aa", "aaa", "λ", "λx", "λλ", "aλ", "aλb", "é", "è", "éa", "x₁",
   mkStr [0x1D538], mkStr [0x1D538, 97], mkStr [97, 0x1D538], mkStr [0x1D539], mkStr [0], mkStr [0, 97], mkStr [97, 0], mkStr [0x10FFFF],
   mkStr [0xE000, 0xD7FF], "decide", "_native", "ax ", " ax", "Ax", "aX", "«»", "\\", "\"", "a.b", "1abc", "a'", "a!", "a?", "_", "α_1",
   mkStr ((List.range 40).map fun i => 97 + i % 26), mkStr ((List.range 600).map fun i => 97 + i % 26), mkStr ((List.range 513).map fun _ => 0x3BB)]
/-- strings for `Name.render`: the strings above and one string around every unsafe character / escape case -/
def renderStrs : List String :=
  strs ++ (chars.filter fun c => !(c.toNat < 0x180 && c.isAlphanum)).flatMap (fun c => [String.ofList [c], String.ofList ['a', c, 'b']]) ++
  [mkStr ((List.range 512).map fun _ => 97), mkStr ((List.range 511).map fun _ => 97), mkStr ((List.range 510).map fun _ => 97),
   mkStr ((List.range 300).map fun i => if i % 2 == 0 then 1 else 97), mkStr ((List.range 200).map fun _ => 0xBB),
   mkStr ((List.range 200).map fun _ => 92), mkStr ((List.range 100).map fun _ => 0xE007F)]
def nA : Name := .str .anonymous "a"
def nB : Name := .str .anonymous "b"
/-- names used as keys and elements: with pairs that render alike (`a.b`: two components / one component with a dot; `3`: a number / a string) -/
def names : List Name :=
  [.anonymous, nA, nB, .str nA "b", .num nA 3, .num nA 4, .str .anonymous "λ", .num .anonymous 0, .str .anonymous "", .str (.num nA 3) "b",
   .str .anonymous "a.b", .str .anonymous "3", .num .anonymous 3, .str .anonymous "0"]
def nameAt (i : Nat) : Name := names.getD (i % names.length) .anonymous
/-- expressions used as hash keys: every constructor, and pairs that differ in one place -/
def exprs : List Expr :=
  [.bvar 0, .bvar 1, .sort .zero, .sort (.succ .zero), .const nA [], .const nA [.zero], .const nB [], .app (.bvar 0) (.bvar 1),
   .app (.bvar 1) (.bvar 0), .lam (.sort .zero) (.bvar 0), .forallE (.sort .zero) (.bvar 0), .lit (.natVal 0), .lit (.natVal 1),
   .lit (.strVal "a"), .lit (.strVal ""), .proj nA 0 (.bvar 0), .proj nA 1 (.bvar 0), .fvar 0 (.sort .zero), .fvar 0 (.bvar 0),
   .letE (.sort .zero) (.bvar 0) (.bvar 0), .lit (.natVal big), .app (.app (.const nA []) (.bvar 0)) (.lit (.strVal "λ")), .bvar big,
   .const (.str .anonymous "a.b") [], .const (.str nA "b") []]
def exprAt (i : Nat) : Expr := exprs.getD (i % exprs.length) (.bvar 0)
def key3At (i : Nat) : Expr × List Expr × Nat :=
  (exprAt (i % 3), (List.range (i / 3 % 3)).map (fun j => exprAt (i / 9 % 2 + j)), i / 18 % 2)
def nestKeys : List NestKey :=
  [⟨nA, [], []⟩, ⟨nB, [], []⟩, ⟨nA, [.zero], []⟩, ⟨nA, [], [.bvar 0]⟩, ⟨nA, [], [.bvar 1]⟩, ⟨nA, [.zero], [.bvar 0]⟩,
   ⟨nA, [.zero, .zero], [.bvar 0]⟩, ⟨.anonymous, [], []⟩, ⟨nA, [.succ .zero], [.bvar 0, .bvar 0]⟩]
def nestKeyAt (i : Nat) : NestKey := nestKeys.getD (i % nestKeys.length) ⟨.anonymous, [], []⟩

/-- hash-container inputs: key sequences of length 0..9 over a small key space (so that the same key is inserted two and three times),
    each with every probe key -/
def keySeqs (n : Nat) : List (List Nat) :=
  [[], [0], [0, 0], [0, 1], [1, 0], [0, 0, 0], [0, 1, 0], [1, 1, 0, 0], [2, 1, 0, 2, 1, 0]] ++
  (List.range 40).map fun i => rList (i + 40) (i % 10) n
/-- Nat keys with colliding hashes: index i ↦ i % 3 + (i / 3 % 3) * 2^64 (`hash (n : Nat) = UInt64.ofNat n`, so the three keys of a residue
    share their hash and only `==` tells them apart) -/
def natKey (i : Nat) : Nat := i % 3 + (i / 3 % 3) * big
def insNat (seq : List Nat) : Ins Nat Nat := ⟨(indexed seq).map fun (j, k) => (natKey k, 10 * j + k)⟩
/-- larger containers (several resizes of the bucket array): `n` insertions of keys `j * 7 % m`, every third one shifted by 2^64 -/
def bigKey (m j : Nat) : Nat := j * 7 % m + (if j % 3 == 0 then big else 0)
def bigIns (n m : Nat) : Ins Nat Nat := ⟨(List.range n).map fun j => (bigKey m j, j)⟩
def bigSizes : List (Nat × Nat) := [(40, 1000), (100, 1000), (100, 30), (64, 16)]

/-- monad parameters: the same operations through a definition that is generic in the monad, used at `SE`
    (the checker's `{m} [Monad m] [MonadExceptOf CheckError m]` definitions, instantiated at `CheckCM`) -/
def bindM {m : Type → Type} [Monad m] (x : m Nat) (f : Nat → m Nat) : m Nat := bind x f
def pureM {m : Type → Type} [Monad m] (a : Nat) : m Nat := pure a
def throwM {m : Type → Type} [Monad m] [MonadExceptOf Nat m] (e : Nat) : m Nat := throw e

def nats : List Nat := [0, 1, 2, 3, 7, 31, 32, 127, 128, 160, 255, 256, 65535, 65536, 2147483647, 2147483648, 4294967295, 4294967296,
  9223372036854775807, 9223372036854775808, big - 1, big, big + 1, 10 ^ 30]
def ints : List Int := [0, 1, -1, 2, -2, 255, -255, 2147483647, -2147483648, 2147483648, 4294967296, -4294967296, 9223372036854775807,
  -9223372036854775808, 9223372036854775808, 18446744073709551615, -18446744073709551615, 18446744073709551616, -18446744073709551617, 10 ^ 30, -(10 ^ 30)]
def w32s : List UInt32 := [0, 1, 2, 31, 32, 33, 126, 127, 128, 159, 160, 161, 173, 255, 256, 65535, 65536, 2147483647, 2147483648, 2147483649,
  4294967294, 4294967295, 917505, 1114111]
def w64s : List UInt64 := [0, 1, 2, 255, 65536, 2147483647, 2147483648, 4294967295, 4294967296, 9223372036854775807, 9223372036854775808,
  9223372036854775809, 18446744073709551614, 18446744073709551615]
/-- a list of characters in the grammar of `qstr`, printed from the LIST (the argument of `String.ofList`; `qstr` prints from the string) -/
def qcs (cs : List Char) : String :=
  if cs.all (fun c => 32 ≤ c.toNat && c.toNat < 127) then
    "\"" ++ (cs.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString).foldl (· ++ ·) "" ++ "\""
  else par ("s" :: cs.map (fun c => toString c.toNat))

def allLines : Lines := Id.run do
  let mut L : Lines := #[]
  let excs : List (Except Nat Nat) := [.error 0, .error 7, .ok 0, .ok 1, .ok 2, .ok 3, .ok 5, .ok 6]
  let opts : List (Option Nat) := [none, some 0, some 1, some 2, some 3, some 5, some 7, some big]
  let smallNats : List Nat := [0, 1, 2, 5, 9, 100, big, 3]
  let stateNats : List Nat := [0, 1, 2, 3, 7, 50, 100000000000000000000, 4]
  let tSt (seed : Nat) : Tbl Nat (Tbl Nat StR) := rTbl2 dom4 dom4 vSt4 seed
  let stc := (List.range 60).flatMap fun i => dom4.map fun s => (rTbl dom4 vSt4 (i + 300), tSt (i + 400), s)
  -- ================= monad operations =================
  let optT := (List.range 30).map fun i => rTbl [0, 1, 2, 3, 5, 7] vOpt (i + 100)
  L := L ++ L2 P "Bind.bind@Option" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => (bind o t.fn : Option Nat)) (cross opts optT)
  L := L ++ L2 P "Bind.bind@Option.lam" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => (do let y ← o; t.fn y : Option Nat)) (cross opts optT)
  L := L ++ L2 P "Bind.bind@Option.const" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => (bind o (fun _ => t.fn 7) : Option Nat)) (cross opts optT)
  L := L ++ L2 P "Bind.bind@Except" (fun (ma : Except Nat Nat) (t : Tbl Nat (Except Nat Nat)) => (bind ma t.fn : Except Nat Nat))
    (cross excs ((List.range 30).map fun i => rTbl [0, 1, 2, 3, 5] vExc (i + 100)))
  L := L ++ L3 P "Bind.bind@CheckCM"
    (fun (x : Tbl Nat StR) (f : Tbl Nat (Tbl Nat StR)) (s : Nat) => (bind (m := SE) (x.fn : SE Nat) (fun a => ((f.fn a).fn : SE Nat))) s) stc
  L := L ++ L3 P "Bind.bind@m"
    (fun (x : Tbl Nat StR) (f : Tbl Nat (Tbl Nat StR)) (s : Nat) => (bindM (m := SE) (x.fn : SE Nat) (fun a => ((f.fn a).fn : SE Nat))) s) stc
  L := L ++ L1 P "Pure.pure@Option" (fun (a : Nat) => (pure a : Option Nat)) smallNats
  L := L ++ L1 P "Pure.pure@Except" (fun (a : Nat) => (pure a : Except Nat Nat)) smallNats
  L := L ++ L2 P "Pure.pure@CheckCM" (fun (a s : Nat) => (pure a : SE Nat) s) (cross smallNats stateNats)
  L := L ++ L2 P "Pure.pure@m" (fun (a s : Nat) => (pureM (m := SE) a) s) (cross smallNats stateNats)
  L := L ++ L1 P "MonadExcept.throw@Except" (fun (e : Nat) => (throw e : Except Nat Nat)) smallNats
  L := L ++ L2 P "MonadExcept.throw@CheckCM" (fun (e s : Nat) => (throw e : SE Nat) s) (cross smallNats stateNats)
  L := L ++ L2 P "MonadExcept.throw@m" (fun (e s : Nat) => (throwM (m := SE) e) s) (cross smallNats stateNats)
  L := L ++ L1 P "MonadState.get" (fun (s : Nat) => (get : SE Nat) s) (List.range 30 ++ stateNats)
  L := L ++ L2 P "MonadState.modifyGet" (fun (t : Tbl Nat (Nat × Nat)) (s : Nat) => (modifyGet t.fn : SE Nat) s)
    (cross ((List.range 30).map fun i => rTbl dom5 vPair (i + 500)) [0, 1, 2, 3, 4, 9])
  L := L ++ L2 P "modify" (fun (t : Tbl Nat Nat) (s : Nat) => (modify t.fn : SE PUnit) s)
    (cross ((List.range 30).map fun i => rTbl dom5 vNat (i + 600)) [0, 1, 2, 3, 4, 9])
  L := L ++ L2 P "Functor.map@Option" (fun (t : Tbl Nat Nat) (o : Option Nat) => (t.fn <$> o : Option Nat))
    (cross ((List.range 30).map fun i => rTbl [0, 1, 2, 3, 5, 7] vNat (i + 150)) opts)
  L := L ++ L1 P "guard@Option" (fun (b : Bool) => (guard (b = true) : Option Unit)) [true, false]
  L := L ++ L1 P "Except.ok" (fun (a : Nat) => (Except.ok a : Except Nat Nat)) smallNats
  L := L ++ L1 P "Except.error" (fun (a : Nat) => (Except.error a : Except Nat Nat)) smallNats
  L := L ++ L1 P "Except.isOk" (fun (ma : Except Nat Nat) => ma.isOk) ((List.range 10).flatMap fun n => [Except.ok n, Except.error n])
  L := L ++ L2 P "Except.map" (fun (t : Tbl Nat Nat) (ma : Except Nat Nat) => Except.map t.fn ma)
    (cross ((List.range 20).map fun i => rTbl [0, 1, 2, 3, 5] vNat (i + 200)) excs)
  L := L ++ L2 P "List.mapM@Option" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.mapM (m := Option) t.fn l)
    (listCases (rTbl dom3 vOpt) (rTbl dom5 (fun r => if r % 7 == 0 then none else some (r / 7 % 6))) 1 40)
  L := L ++ L3 P "List.mapM@CheckCM"
    (fun (t : Tbl Nat (Tbl Nat StR)) (l : List Nat) (s : Nat) => (List.mapM (m := SE) (fun a => ((t.fn a).fn : SE Nat)) l) s)
    (((indexed (listsUpTo dom3 4)).map fun (i, l) => (tSt (i * 13 + 1000), l, i % 4)) ++
     (List.range 40).map fun i => (tSt (i + 5000), rList (i + 61) (5 + i % 6) 4, i % 4))
  L := L ++ L2 P "List.forM@Except" (fun (l : List Nat) (t : Tbl Nat (Except Nat PUnit)) => List.forM (m := Except Nat) l t.fn)
    ((listCases (rTbl dom3 vExcU) (rTbl dom5 vExcU) 1 40).map fun (t, l) => (l, t))
  L := L ++ L2 P "List.filterMapM@Option" (fun (t : Tbl Nat (Option (Option Nat))) (l : List Nat) => List.filterMapM (m := Option) t.fn l)
    (listCases (rTbl dom3 vOptOpt) (rTbl dom5 vOptOpt) 1 40)
  L := L ++ L3 P "Array.foldlM@Except"
    (fun (t : Tbl Nat (Tbl Nat (Except Nat Nat))) (init : Nat) (l : List Nat) =>
      Array.foldlM (m := Except Nat) (fun b a => (t.fn b).fn a) init l.toArray)
    (((indexed (listsUpTo dom3 4)).map fun (i, l) => (rTbl2 dom4 dom5 vExc4 (i * 11 + 7000), i % 4, l)) ++
     (List.range 40).map fun i => (rTbl2 dom4 dom5 vExc4 (i + 8000), i % 4, rList (i + 71) (5 + i % 8) 5))
  -- ================= arrays =================
  let boolCases := listCases (rTbl dom3 vBool) (rTbl dom5 (fun r => r % 6 != 0)) 2 60
  L := L ++ L2 P "Array.all" (fun (l : List Nat) (t : Tbl Nat Bool) => l.toArray.all t.fn) (boolCases.map fun (t, l) => (l, t))
  L := L ++ L3 P "Array.foldl" (fun (t : Tbl Nat (Tbl Nat Nat)) (init : Nat) (l : List Nat) => l.toArray.foldl (fun b a => (t.fn b).fn a) init)
    (((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range 2).map fun j => (rTbl2 (List.range 9) dom5 vNat (i * 11 + j * 991 + 100), (i + j) % 4, l)) ++
     (List.range 60).map fun i => (rTbl2 (List.range 9) dom5 vNat (i + 9000), i % 4, rList (i + 71) (5 + i % 8) 5))
  L := L ++ L2 P "Array.contains@Nat" (fun (l : List Nat) (a : Nat) => l.toArray.contains a)
    ((listsUpTo dom3 3).flatMap (fun l => [0, 1, 2, 3].map fun a => (l, a)) ++ (List.range 60).map (fun i => (rList (i + 10) (i % 9) 6, i % 7)) ++
     [([big], big), ([big], 0), ([big + 1, big], big), ([0], big)])
  L := L ++ L2 P "Array.contains@NestKey" (fun (l : List NestKey) (a : NestKey) => l.toArray.contains a)
    ((List.range 60).flatMap fun i => (List.range nestKeys.length).map fun j => ((rList (i + 20) (i % 6) nestKeys.length).map nestKeyAt, nestKeyAt j))
  L := L ++ L1 P "Array.emptyWithCapacity" (fun (n : Nat) => (Array.emptyWithCapacity (α := Nat) n).toList) [0, 1, 2, 5, 16, 1000]
  L := L ++ L2 P "Array.map" (fun (t : Tbl Nat Nat) (l : List Nat) => (l.toArray.map t.fn).toList) (listCases (rTbl dom3 vNat) (rTbl dom5 vNat) 1 60)
  L := L ++ L2 P "Array.push" (fun (l : List Nat) (v : Nat) => (l.toArray.push v).toList)
    ((indexed natLists).flatMap fun (i, l) => [(l, 7), (l, [0, 1, big][i % 3]!)])
  L := L ++ L1 P "Array.range" (fun (n : Nat) => (Array.range n).toList) (List.range 40 ++ [64, 100, 255, 256, 257, 1000])
  L := L ++ L2 P "Array.replicate" (fun (n v : Nat) => (Array.replicate n v).toList) (cross (List.range 20 ++ [64, 300]) [0, 7, big])
  L := L ++ L3 P "Array.set!" (fun (l : List Nat) (i v : Nat) => (l.toArray.set! i v).toList)
    (idxLists.flatMap fun l => (idxFor l.length).flatMap fun i => [(l, i, 99), (l, i, 0)])
  L := L ++ L1 P "Array.toList" (fun (l : List Nat) => (l.foldl (fun a x => a.push x) (#[] : Array Nat)).toList) natLists
  L := L ++ L1 P "List.toArray" (fun (l : List Nat) => (List.toArray l).foldr (fun x acc => x :: acc) []) natLists
  -- `xs[i]` (GetElem.getElem with a proof of `i < size`): only in-range indices exist on the Lean side
  L := L ++ L2 P "GetElem.getElem@Array" (fun (l : List Nat) (i : Nat) => let a := l.toArray; if h : i < a.size then a[i] else 424242)
    ((natLists ++ idxLists).flatMap fun l => (List.range l.length).map fun i => (l, i))
  L := L ++ L2 P "GetElem.getElem@List" (fun (l : List Nat) (i : Nat) => if h : i < l.length then l[i] else 424242)
    ((natLists ++ idxLists).flatMap fun l => (List.range l.length).map fun i => (l, i))
  -- ================= Bool, Char, UInt32 =================
  L := L ++ L1 P "Bool.not" (fun (b : Bool) => Bool.not b) [true, false]
  L := L ++ L1 P "Char.ofNat" Char.ofNat ofNatArgs
  L := L ++ L1 P "Char.toString" Char.toString chars
  L := L ++ L1 P "Char.toUpper" Char.toUpper chars
  L := L ++ L1 P "Char.val" Char.val chars
  L := L ++ L1 P "UInt32.toNat" UInt32.toNat (w32s ++ (List.range 300).map fun i => UInt32.ofNat (rnd 5 i 4294967296))
  L := L ++ L1 P "Lean.isIdFirst" Lean.isIdFirst chars
  L := L ++ L1 P "Lean.isIdRest" Lean.isIdRest chars
  -- ================= lists =================
  L := L ++ L2 P "List.any" (fun (l : List Nat) (t : Tbl Nat Bool) => l.any t.fn) (boolCases.map fun (t, l) => (l, t))
  L := L ++ L1 P "List.eraseDups@Nat" (fun (l : List Nat) => l.eraseDups) (listsUpTo dom3 4 ++ (List.range 60).map (fun i => rList (i + 900) (1 + i % 14) (2 + i % 5)))
  L := L ++ L1 P "List.eraseDups@Name" (fun (l : List Name) => l.eraseDups)
    ((listsUpTo [nA, nB, .num nA 3] 3) ++ (List.range 60).map (fun i => (rList (i + 950) (1 + i % 9) names.length).map nameAt))
  L := L ++ L2 P "List.filter" (fun (t : Tbl Nat Bool) (l : List Nat) => l.filter t.fn) boolCases
  L := L ++ L2 P "List.filterMap" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.filterMap t.fn l) (listCases (rTbl dom3 vOpt) (rTbl dom5 vOpt) 1 40)
  L := L ++ L2 P "List.findIdx?" (fun (t : Tbl Nat Bool) (l : List Nat) => List.findIdx? t.fn l) (listCases (rTbl dom3 vBool) (rTbl dom5 (fun r => r % 6 == 0)) 1 40)
  L := L ++ L2 P "List.findSome?" (fun (t : Tbl Nat (Option Nat)) (l : List Nat) => List.findSome? t.fn l)
    (listCases (rTbl dom3 (fun r => if r % 3 != 0 then none else some (r / 3 % 60))) (rTbl dom5 (fun r => if r % 5 != 0 then none else some (r / 5 % 60))) 1 40)
  L := L ++ L2 P "List.flatMap" (fun (t : Tbl Nat (List Nat)) (l : List Nat) => l.flatMap t.fn) (listCases (rTbl dom3 vList) (rTbl dom5 vList) 2 60)
  L := L ++ L1 P "List.flatten" (fun (ll : List (List Nat)) => ll.flatten)
    (listsUpTo [[], [0], [1, 2], [3, 4, 5]] 4 ++ (List.range 40).map (fun i => (List.range (i % 7)).map fun j => rList (i * 31 + j) (rnd (i + 3) j 4) 10))
  L := L ++ L1 P "List.getLast?" (fun (l : List Nat) => l.getLast?) natLists
  L := L ++ L1 P "List.head?" (fun (l : List Nat) => l.head?) natLists
  L := L ++ L2 P "List.headD" (fun (l : List Nat) (d : Nat) => l.headD d) ((indexed natLists).map fun (i, l) => (l, [0, 7, 99][i % 3]!))
  L := L ++ L2 P "List.mapIdx" (fun (t : Tbl Nat (Tbl Nat Nat)) (l : List Nat) => l.mapIdx (fun i x => (t.fn i).fn x))
    (((indexed (listsUpTo dom3 4)).flatMap fun (i, l) => (List.range 2).map fun j => (rTbl2 (List.range 6) dom3 (· % 1000) (i * 11 + j * 991 + 300), l)) ++
     (List.range 60).map fun i => (rTbl2 (List.range 14) dom5 (· % 1000) (i + 9500), rList (i + 71) (5 + i % 8) 5))
  L := L ++ L2 P "List.replicate@Nat" (fun (n a : Nat) => List.replicate n a) (cross (List.range 20 ++ [64, 300]) [0, 7, big])
  L := L ++ L2 P "List.replicate@Char" (fun (n : Nat) (a : Char) => List.replicate n a)
    (cross (List.range 8 ++ [64, 300]) ['0', 'a', Char.ofNat 955, Char.ofNat 0x1D538])
  L := L ++ L1 P "List.sum@Nat" (fun (l : List Nat) => l.sum) natLists
  L := L ++ L2 P "List.zipIdx" (fun (l : List Nat) (n : Nat) => l.zipIdx n) ((indexed natLists).flatMap fun (i, l) => [(l, 0), (l, [1, 5, 100, big - 1][i % 4]!)])
  -- ================= Option =================
  L := L ++ L2 P "Option.bind" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => o.bind t.fn) (cross opts optT)
  L := L ++ L2 P "Option.bind.lam" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => o.bind (fun y => t.fn y)) (cross opts optT)
  L := L ++ L2 P "Option.bind.const" (fun (o : Option Nat) (t : Tbl Nat (Option Nat)) => o.bind (fun _ => t.fn 7)) (cross opts optT)
  L := L ++ L2 P "Option.getD" (fun (o : Option Nat) (d : Nat) => o.getD d) (cross opts [0, 1, 42, big])
  L := L ++ L1 P "Option.isNone" (fun (o : Option Nat) => o.isNone) opts
  -- ================= hash containers =================
  let seqs := keySeqs 9
  let nN := names.length
  L := L ++ L3 P "Std.HashMap.getD@Nat" (fun (m : Ins Nat Nat) (k d : Nat) => m.map.getD k d)
    ((seqs.flatMap fun s => (List.range 9).map fun k => (insNat s, natKey k, if k % 2 == 0 then 0 else 99)) ++
     bigSizes.flatMap fun (n, m) => [0, 1, 7, 14, 21, 63, 700, big, big + 7, big + 21, big + 700, 2 * big].map fun k => (bigIns n m, k, 4242))
  L := L ++ L3 P "Std.HashMap.getD@Name"
    (fun (m : Ins Name (List Name)) (k : Name) (d : List Name) =>
      ((m.kvs.foldl (fun mm kv => mm.insert kv.1 kv.2.toArray) ({} : Std.HashMap Name (Array Name))).getD k d.toArray).toList)
    ((List.range 30).flatMap fun i =>
      let m : Ins Name (List Name) :=
        ⟨(List.range (i % 7)).map fun j => (nameAt (rnd (i + 60) (2 * j) nN), (rList (i * 31 + j) (rnd (i + 60) (2 * j + 1) 3) nN).map nameAt)⟩
      (List.range 5).map fun k => (m, nameAt (i + 2 * k), if k % 2 == 0 then [] else [nB]))
  L := L ++ L1 P "Std.HashMap.isEmpty@Nat" (fun (m : Ins Nat Nat) => m.map.isEmpty) (seqs.map insNat)
  L := L ++ L1 P "Std.HashMap.isEmpty@Name" (fun (m : Ins Name Nat) => m.map.isEmpty)
    ((keySeqs nN).map fun s => ⟨(indexed s).map fun (j, k) => (nameAt k, j)⟩)
  L := L ++ L1 P "Std.HashMap.size@Nat" (fun (m : Ins Nat Nat) => m.map.size)
    (seqs.map insNat ++ (List.range 200).map (fun i => insNat (rList (i + 300) (i % 23) (1 + i % 9))) ++ bigSizes.map (fun (n, m) => bigIns n m))
  L := L ++ L1 P "Std.HashMap.size@Name" (fun (m : Ins Name Nat) => m.map.size)
    (((keySeqs nN) ++ (List.range 150).map fun i => rList (i + 400) (i % 17) (1 + i % nN)).map fun s => ⟨(indexed s).map fun (j, k) => (nameAt k, j)⟩)
  L := L ++ L1 P "Std.HashMap.size@ExprListNat" (fun (m : Ins (Expr × List Expr × Nat) Nat) => m.map.size)
    (((keySeqs 36) ++ (List.range 150).map fun i => rList (i + 500) (i % 13) (1 + i % 36)).map fun s => ⟨(indexed s).map fun (j, k) => (key3At k, j)⟩)
  L := L ++ L2 P "Std.HashSet.contains@Nat" (fun (s : Ins Nat Unit) (x : Nat) => s.set.contains x)
    ((seqs.flatMap fun s => (List.range 9).map fun k => (insOf (s.map natKey), natKey k)) ++
     bigSizes.flatMap fun (n, m) => [0, 1, 7, 14, 21, 63, 700, big, big + 7, big + 21, big + 700, 2 * big].map fun k => (insOf ((bigIns n m).kvs.map (·.1)), k))
  L := L ++ L2 P "Std.HashSet.contains@Name" (fun (s : Ins Name Unit) (x : Name) => s.set.contains x)
    ((keySeqs nN).flatMap fun s => (List.range nN).map fun k => (insOf (s.map nameAt), nameAt k))
  L := L ++ L2 P "Std.HashSet.contains@Expr" (fun (s : Ins Expr Unit) (x : Expr) => s.set.contains x)
    (((keySeqs exprs.length) ++ [List.range exprs.length]).flatMap fun s => (List.range exprs.length).filterMap fun k =>
      if (s.length + k) % 2 == 0 || s.contains k then some (insOf (s.map exprAt), exprAt k) else none)
  L := L ++ L2 P "Std.HashSet.insert@Nat" (fun (s : Ins Nat Unit) (x : Nat) => s.set.insert x)
    (seqs.flatMap fun s => (List.range 9).map fun k => (insOf (s.map natKey), natKey k))
  L := L ++ L2 P "Std.HashSet.insert@Name" (fun (s : Ins Name Unit) (x : Name) => s.set.insert x)
    ((keySeqs nN).flatMap fun s => (List.range nN).filterMap fun k => if (s.length + k) % 2 == 0 || s.contains k then some (insOf (s.map nameAt), nameAt k) else none)
  L := L ++ L2 P "Std.HashSet.insert@Expr" (fun (s : Ins Expr Unit) (x : Expr) => s.set.insert x)
    ((keySeqs exprs.length).flatMap fun s => (List.range exprs.length).filterMap fun k =>
      if (s.length + k) % 3 == 0 || s.contains k then some (insOf (s.map exprAt), exprAt k) else none)
  L := L ++ L0 P "EmptyCollection.emptyCollection@HashMap" (∅ : Std.HashMap Nat Nat)
  L := L ++ L0 P "EmptyCollection.emptyCollection@HashSet" (∅ : Std.HashSet Name)
  -- ================= strings =================
  let alpha : List Char := ['a', 'b', Char.ofNat 955, Char.ofNat 0x1D538, Char.ofNat 0]
  L := L ++ L3 P "String.foldl" (fun (t : Tbl Nat (Tbl Char Nat)) (init : Nat) (s : String) => s.foldl (fun a c => (t.fn a).fn c) init)
    ((List.range 300).map fun i =>
      (rTbl2 (List.range 9) alpha vNat (i + 12000), i % 4, String.ofList ((rList (i + 77) (i % 11) alpha.length).map fun k => alpha.getD k 'a')))
  L := L ++ L2 P "String.intercalate" String.intercalate
    (cross ["", ", ", "λ", "ab"] (listsUpTo ["", "a", "bc", "λβ"] 3 ++ [["x y", "q\"r", "b\\s", ", ", ""], ["", "", "", ""]]))
  L := L ++ L1 P "String.length" String.length (renderStrs ++ strs.flatMap fun s => strs.take 12 |>.map fun t => s ++ t)
  L := L ++ (((listsUpTo alpha 3) ++ strs.map String.toList ++ chars.map (fun c => [c, 'a', c])).toArray.map fun cs =>
    (⟨"String.ofList", [qcs cs], sx P (String.ofList cs)⟩ : Line))
  L := L ++ L2 P "String.startsWith" (fun (s pat : String) => s.startsWith pat) (cross strs strs)
  L := L ++ L1 P "Sum.inl" (fun (s : String) => (Sum.inl s : String ⊕ Nat)) (strs.take 30)
  L := L ++ L1 P "Sum.inr" (fun (n : Nat) => (Sum.inr n : String ⊕ Nat)) nats
  L := L ++ L1 P "ToString.toString@Nat" (fun (n : Nat) => toString n)
    (dedupNat (List.range 120 ++ nats ++ (List.range 40).flatMap (fun k => [10 ^ k - 1, 10 ^ k, 10 ^ k + 1]) ++ (List.range 60).map (fun i => rnd 11 i (10 ^ (1 + i % 40)))))
  L := L ++ L1 P "ToString.toString@String" (fun (s : String) => toString s) strs
  L := L ++ L1 P "ToString.toString@Bool" (fun (b : Bool) => toString b) [true, false]
  let renderNames : List Name :=
    names ++ renderStrs.map (fun s => Name.str .anonymous s) ++ (strs.take 30).map (fun s => Name.str (.num (.str .anonymous s) 12) s) ++
    nats.map (fun n => Name.num .anonymous n) ++ nats.map (fun n => Name.num (.str .anonymous "x") n) ++
    (List.range 60).map (fun i => (List.range (1 + i % 9)).foldl (fun (n : Name) j =>
      if rnd (i + 3) j 3 == 0 then .num n (rnd (i + 5) j 1000) else .str n (strs.getD (rnd (i + 7) j 46) "")) .anonymous) ++
    [(List.range 200).foldl (fun (n : Name) j => .str n (if j % 2 == 0 then "ab" else "c")) .anonymous,
     (List.range 300).foldl (fun (n : Name) j => .num n j) .anonymous,
     (List.range 120).foldl (fun (n : Name) j => .str n (if j % 3 == 0 then "a b" else "abcd")) .anonymous]
  L := L ++ L1 P "ToString.toString@Name" (fun (n : Name) => toString n) renderNames
  L := L ++ L1 P "ToString.toString@ListName" (fun (l : List Name) => toString l)
    (listsUpTo [nA, .num nA 3, .str .anonymous "a b"] 3 ++ (List.range 40).map (fun i => (rList (i + 950) (1 + i % 9) 10).map nameAt) ++ [renderNames.take 40])
  L := L ++ L2 P "Nat.toDigits" Nat.toDigits
    (cross [16, 10, 2, 8, 3, 17, 36] (List.range 21 ++ [31, 32, 255, 256, 4095, 4096, 65535, 65536, 0x10FFFF, 4294967295, 4294967296, big - 1, big, 10 ^ 30]))
  L := L ++ L1 P "Nat.log2" Nat.log2
    (dedupNat (List.range 70 ++ (List.range 70).flatMap (fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1]) ++ [2 ^ 200, 2 ^ 256 - 1, 10 ^ 30]))
  L := L ++ L0 P "PUnit.unit" (PUnit.unit : PUnit.{1})
  let appCases := (cross (listsUpTo dom3 2) (listsUpTo dom3 2)) ++ (List.range 60).map fun i => (rList (i + 1) (i % 9) 9, rList (i + 100) (i % 7) 9)
  L := L ++ L2 P "HAppend.hAppend@List" (fun (a b : List Nat) => a ++ b) appCases
  L := L ++ L2 P "HAppend.hAppend@Array" (fun (a b : List Nat) => (a.toArray ++ b.toArray).toList) appCases
  L := L ++ L2 P "HAppend.hAppend@ArrayList" (fun (a b : List Nat) => (a.toArray ++ b : Array Nat).toList) appCases
  L := L ++ L2 P "HAppend.hAppend@String" (fun (a b : String) => a ++ b) (cross (strs.take 31) (strs.take 31))
  -- ================= comparisons =================
  L := L ++ L2 P "LE.le@Nat" (fun (a b : Nat) => decide (a ≤ b)) (cross nats nats)
  L := L ++ L2 P "LT.lt@Nat" (fun (a b : Nat) => decide (a < b)) (cross nats nats)
  L := L ++ L2 P "LE.le@Int" (fun (a b : Int) => decide (a ≤ b)) (cross ints ints)
  L := L ++ L2 P "LT.lt@Int" (fun (a b : Int) => decide (a < b)) (cross ints ints)
  L := L ++ L2 P "LE.le@UInt32" (fun (a b : UInt32) => decide (a ≤ b)) (cross w32s w32s)
  L := L ++ L2 P "LT.lt@UInt32" (fun (a b : UInt32) => decide (a < b)) (cross w32s w32s)
  L := L ++ L2 P "LE.le@UInt64" (fun (a b : UInt64) => decide (a ≤ b)) (cross w64s w64s)
  L := L ++ L2 P "LT.lt@UInt64" (fun (a b : UInt64) => decide (a < b)) (cross w64s w64s)
  return L

/-! ## Lean-side cross-checks: the function recorded above (the compiled function) against a second route to it; all must be 0.
    (name, number compared, number that differ) -/
def xc {α : Type} (name : String) (xs : List α) (ok : α → Bool) : String × Nat × Nat :=
  (name, xs.length, (xs.filter fun x => !ok x).length)
def xchecks : List (String × Nat × Nat) :=
  let setC := idxLists.flatMap fun l => (idxFor l.length).map fun i => (l, i)
  [ xc "Array.set! = Array.setIfInBounds" setC (fun (l, i) => l.toArray.set! i 99 == l.toArray.setIfInBounds i 99),
    xc "(xs.set! i v).toList = xs.toList.set i v" setC (fun (l, i) => (l.toArray.set! i 99).toList == l.set i 99),
    xc "(xs.set! i v).size = xs.size" setC (fun (l, i) => (l.toArray.set! i 99).size == l.length),
    xc "xs[i] (GetElem) = xs[i]? .get! = xs.toList[i]" (natLists.flatMap fun l => (List.range l.length).map fun i => (l, i))
      (fun (l, i) => let a := l.toArray; (if h : i < a.size then some a[i] else none) == a[i]? && a[i]? == l[i]?),
    xc "Array.range n = (List.range n).toArray" (List.range 300) (fun n => Array.range n == (List.range n).toArray),
    xc "(Array.push xs v).toList = xs.toList ++ [v]" natLists (fun l => (l.toArray.push 7).toList == l ++ [7]),
    xc "Array.contains = List.contains (toList)" (cross natLists [0, 1, 2, 5]) (fun (l, a) => l.toArray.contains a == l.contains a),
    xc "Array.all = List.all (toList)" natLists (fun l => l.toArray.all (· < 2) == l.all (· < 2)),
    xc "Array.foldl = List.foldl (toList)" natLists (fun l => l.toArray.foldl (fun b a => 3 * b + a) 1 == l.foldl (fun b a => 3 * b + a) 1),
    xc "Char.ofNat n = (if n.isValidChar then n else 0) on toNat" ofNatArgs
      (fun n => (Char.ofNat n).toNat == (if n < 0xD800 || (0xDFFF < n && n < 0x110000) then n else 0)),
    xc "Char.val c = c.toNat (as UInt32.toNat)" chars (fun c => c.val.toNat == c.toNat),
    xc "String.length s = s.toList.length" renderStrs (fun s => s.length == s.toList.length),
    xc "String.ofList cs |>.toList = cs" (strs.map String.toList) (fun cs => (String.ofList cs).toList == cs),
    xc "s.startsWith p = p.toList.isPrefixOf s.toList" (cross strs strs) (fun (s, p) => s.startsWith p == p.toList.isPrefixOf s.toList),
    xc "String.foldl f a s = s.toList.foldl f a" strs (fun s => s.foldl (fun a c => 31 * a + c.toNat) 7 == s.toList.foldl (fun a c => 31 * a + c.toNat) 7),
    xc "(s ++ t).toList = s.toList ++ t.toList" (cross (strs.take 31) (strs.take 31)) (fun (s, t) => (s ++ t).toList == s.toList ++ t.toList),
    xc "c.toString = String.ofList [c]" chars (fun c => c.toString == String.ofList [c]),
    xc "List.mapIdx f l = (l.zipIdx).map (fun (x, i) => f i x)" natLists (fun l => l.mapIdx (fun i x => 1000 * i + x) == l.zipIdx.map (fun (x, i) => 1000 * i + x)),
    xc "List.flatMap f l = (l.map f).flatten" natLists (fun l => l.flatMap (fun x => [x, x + 1]) == (l.map (fun x => [x, x + 1])).flatten),
    xc "List.sum = foldr (+) 0" natLists (fun l => l.sum == l.foldr (· + ·) 0),
    xc "UInt32 a ≤ b = (a.toNat ≤ b.toNat), a < b = (a.toNat < b.toNat)" (cross w32s w32s)
      (fun (a, b) => decide (a ≤ b) == decide (a.toNat ≤ b.toNat) && decide (a < b) == decide (a.toNat < b.toNat)),
    xc "UInt64 a ≤ b = (a.toNat ≤ b.toNat), a < b = (a.toNat < b.toNat)" (cross w64s w64s)
      (fun (a, b) => decide (a ≤ b) == decide (a.toNat ≤ b.toNat) && decide (a < b) == decide (a.toNat < b.toNat)),
    xc "HashSet Nat (colliding hashes): (s.insert x).contains y = (x == y || s.contains y)" (cross (keySeqs 9) (cross (List.range 9) (List.range 9)))
      (fun (s, x, y) => ((insOf (s.map natKey)).set.insert (natKey x)).contains (natKey y) == (x == y || (insOf (s.map natKey)).set.contains (natKey y))),
    xc "HashMap Nat (colliding hashes): m.size = number of distinct keys inserted; isEmpty = (size == 0)" (keySeqs 9)
      (fun s => (insNat s).map.size == s.eraseDups.length && (insNat s).map.isEmpty == ((insNat s).map.size == 0)),
    xc "hash (natKey i) = hash (natKey (i % 3))  (the Nat keys of one residue collide)" (List.range 9) (fun i => hash (natKey i) == hash (natKey (i % 3))),
    xc "HashMap Name: m.size = number of distinct keys inserted" (keySeqs names.length)
      (fun s => (Ins.map (⟨s.map fun k => (nameAt k, k)⟩ : Ins Name Nat)).size == s.eraseDups.length),
    xc "the names are pairwise different (==)" (cross (List.range names.length) (List.range names.length)) (fun (i, j) => (nameAt i == nameAt j) == (i == j)),
    xc "the expressions are pairwise different (==)" (cross (List.range exprs.length) (List.range exprs.length)) (fun (i, j) => (exprAt i == exprAt j) == (i == j)) ]

end EvalCoremap3

/-! Kernel-checked instances of edge cases (the LOGICAL definitions, not the compiled code): `decide` evaluates them in Lean's kernel. -/
example : Char.ofNat 0xD800 = Char.ofNat 0 := by decide
example : Char.ofNat 0xDFFF = Char.ofNat 0 := by decide
example : Char.ofNat 0x110000 = Char.ofNat 0 := by decide
example : (Char.ofNat 0xD7FF).toNat = 0xD7FF ∧ (Char.ofNat 0xE000).toNat = 0xE000 ∧ (Char.ofNat 0x10FFFF).toNat = 0x10FFFF := by decide
example : (#[1, 2, 3] : Array Nat).set! 3 9 = #[1, 2, 3] ∧ (#[1, 2, 3] : Array Nat).set! 2 9 = #[1, 2, 9] ∧ (#[] : Array Nat).set! 0 9 = #[] := by decide
example : (Array.range 3 = #[0, 1, 2]) ∧ (Array.replicate 2 7 = #[7, 7]) ∧ ((#[1] : Array Nat).push 2 = #[1, 2]) := by decide
example : ([5, 6].mapIdx (fun i x => 10 * i + x) = [5, 16]) ∧ ([1, 2].flatMap (fun x => [x, x]) = [1, 1, 2, 2]) := by decide
example : ¬ ((2147483648 : UInt32) ≤ 1) ∧ (1 : UInt32) < 2147483648 := by decide

def main (args : List String) : IO UInt32 := do
  let dir := args.getD 0 "golden"
  IO.FS.createDirAll dir
  let ls := EvalCoremap3.allLines
  let mut byFn : Std.HashMap String (Array String) := {}
  let mut order : Array String := #[]
  for l in ls do
    let line := "\t".intercalate (l.fn :: l.args ++ [l.res])
    match byFn.get? l.fn with
    | none =>
      byFn := byFn.insert l.fn #[line]
      order := order.push l.fn
    | some a => byFn := byFn.insert l.fn (a.push line)
  for fn in order do
    IO.FS.writeFile (dir ++ "/" ++ fn ++ ".tsv") ("\n".intercalate ((byFn.get? fn).getD #[]).toList ++ "\n")
  let xs := EvalCoremap3.xchecks
  let bad := (xs.filter fun x => x.2.2 != 0).length
  IO.FS.writeFile (dir ++ "/LEAN_CROSSCHECKS.txt")
    ("\n".intercalate (xs.map fun (n, k, b) => s!"{n}\tcompared={k}\tdiffer={b}") ++ "\n")
  for (n, k, b) in xs do
    IO.println s!"crosscheck {n}: compared={k} differ={b}"
  IO.println s!"probe ids={order.size} cases={ls.size} crosschecks_failed={bad}"
  return (if bad == 0 then 0 else 1)
