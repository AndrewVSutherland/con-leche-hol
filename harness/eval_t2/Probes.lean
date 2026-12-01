open ConLeche

/-! Probes of the Lean-core -> HOL entries of harness/t2/coremap.py that no computable trusted definition reaches (or reaches only on part of
    their domain): each line is a HOL term (the entry's HOL image, as gen.py emits it) and the value of the Lean-core expression it translates.
    `PROBE:KNOWN_*` groups are expected deviations (reported, not counted as failures). -/
def hl (l : List Nat) : String := "[" ++ "; ".intercalate (l.map toString) ++ "]"
def hpl (l : List (Nat × Nat)) : String := "[" ++ "; ".intercalate (l.map fun (a, b) => s!"({a}, {b})") ++ "]"
def pr (g : String) (h : String) (v : String) : Line := ⟨"PROBE:" ++ g, [h], v⟩

def allProbes (p : Pool) : Lines := Id.run do
  let ls : List (List Nat) := [[], [1], [1, 2, 3], [5, 0, 7, 2], [9, 9, 9, 9, 9, 9]]
  let ns : List Nat := [0, 1, 2, 3, 7, 10, 255, 18446744073709551616]
  let mut L : Lines := #[]
  for l in ls do
    L := L.push (pr "foldl" s!"FOLDL (\\a x. a * 10 + x) 0 {hl l}" (sx p (l.foldl (fun a x => a * 10 + x) 0)))
    L := L.push (pr "foldl" s!"FOLDL (\\a x. a - x) 100 {hl l}" (sx p (l.foldl (fun a x => a - x) 100)))
    L := L.push (pr "foldr" s!"FOLDR (\\x a. a * 10 + x) 0 {hl l}" (sx p (l.foldr (fun x a => a * 10 + x) 0)))
    L := L.push (pr "foldr" s!"FOLDR (\\x a. x - a) 5 {hl l}" (sx p (l.foldr (fun x a => x - a) 5)))
    L := L.push (pr "find" s!"FIND (\\x. x > 2) {hl l}" (sx p (l.find? (· > 2))))
    L := L.push (pr "find" s!"FIND (\\x. x = 0) {hl l}" (sx p (l.find? (· == 0))))
    L := L.push (pr "list" s!"REVERSE {hl l}" (sx p l.reverse))
    L := L.push (pr "list" s!"MAP (\\x. x + 1) {hl l}" (sx p (l.map (· + 1))))
    L := L.push (pr "list" s!"EVERY (\\x. x < 6) {hl l}" (sx p (l.all (· < 6))))
    L := L.push (pr "list" s!"MEM 7 {hl l}" (sx p (l.contains 7)))
    L := L.push (pr "list" s!"LENGTH {hl l}" (sx p l.length))
    L := L.push (pr "list" s!"NULL {hl l}" (sx p l.isEmpty))
    L := L.push (pr "list" s!"{hl l} ++ [4; 4]" (sx p (l ++ [4, 4])))
    for k in [0, 1, 2, 3, 5, 7] do
      L := L.push (pr "take_drop" s!"TAKE {k} {hl l}" (sx p (l.take k)))
      L := L.push (pr "take_drop" s!"DROP {k} {hl l}" (sx p (l.drop k)))
      L := L.push (pr "getD" s!"CL_List_getD {hl l} {k} 42" (sx p (l.getD k 42)))
      L := L.push (pr "getD" s!"oEL {k} {hl l}" (sx p (l[k]?)))
    for k in [0, 1, 5] do
      L := L.push (pr "range" s!"COUNT_LIST {k}" (sx p (List.range k)))
  let eq : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3), (5, 5)]
  for (a, b) in eq do
    L := L.push (pr "zip" s!"ZIP ({hl (List.range a)}, {hl (List.range b)})" (sx p ((List.range a).zip (List.range b))))
  for (a, b) in [(0, 1), (1, 0), (2, 1), (1, 3), (0, 2)] do
    L := L.push (pr "zip" s!"ZIP ({hl (List.range a)}, {hl (List.range b)})" (sx p ((List.range a).zip (List.range b))))
  for a in ns do for b in ns do
    L := L.push (pr "nat" s!"{a} - {b}" (sx p (a - b)))
    L := L.push (pr "nat" s!"{a} DIV {b}" (sx p (a / b)))
    L := L.push (pr "nat" s!"{a} MOD {b}" (sx p (a % b)))
    L := L.push (pr "nat" s!"gcd {a} {b}" (sx p (Nat.gcd a b)))
    L := L.push (pr "nat" s!"MIN {a} {b}" (sx p (min a b)))
    L := L.push (pr "nat" s!"MAX {a} {b}" (sx p (max a b)))
    L := L.push (pr "nat" s!"{a} + {b}" (sx p (a + b)))
    L := L.push (pr "nat" s!"{a} * {b}" (sx p (a * b)))
    L := L.push (pr "nat" s!"CL_Nat_land {a} {b}" (sx p (Nat.land a b)))
    L := L.push (pr "nat" s!"CL_Nat_lor {a} {b}" (sx p (Nat.lor a b)))
    L := L.push (pr "nat" s!"CL_Nat_xor {a} {b}" (sx p (Nat.xor a b)))
    if b ≤ 70 then
      L := L.push (pr "nat" s!"CL_Nat_shiftLeft {a} {b}" (sx p (Nat.shiftLeft a b)))
      L := L.push (pr "nat" s!"CL_Nat_shiftRight {a} {b}" (sx p (Nat.shiftRight a b)))
      if a ≤ 10 then L := L.push (pr "nat" s!"{a} ** {b}" (sx p (a ^ b)))
  -- words
  let ws : List UInt64 := [0, 1, 2, 7, 4294967295, 4294967296, 9223372036854775808, 18446744073709551615]
  for a in ws do
    L := L.push (pr "word64" s!"w2n ({a}w : word64)" (sx p a.toNat))
    L := L.push (pr "word64" s!"w2w ({a}w : word64) : word32" (sx p a.toUInt32))
    for b in ws do
      L := L.push (pr "word64" s!"word_div ({a}w : word64) {b}w" (sx p (a / b)))
      L := L.push (pr "word64" s!"word_mod ({a}w : word64) {b}w" (sx p (a % b)))
      L := L.push (pr "word64" s!"({a}w : word64) + {b}w" (sx p (a + b)))
      L := L.push (pr "word64" s!"({a}w : word64) - {b}w" (sx p (a - b)))
      L := L.push (pr "word64" s!"({a}w : word64) * {b}w" (sx p (a * b)))
      L := L.push (pr "word64" s!"word_ls ({a}w : word64) {b}w" (sx p (decide (a ≤ b))))
      L := L.push (pr "word64" s!"word_lo ({a}w : word64) {b}w" (sx p (decide (a < b))))
      L := L.push (pr "word64" s!"CL_UInt64_max ({a}w : word64) {b}w" (sx p (max a b)))
      L := L.push (pr "word64" s!"({a}w : word64) = {b}w" (sx p (a == b)))
  let w32 : List UInt32 := [0, 1, 7, 65535, 2147483648, 4294967295]
  for a in w32 do
    L := L.push (pr "word32" s!"w2w ({a}w : word32) : word64" (sx p a.toUInt64))
    for k in [13, 15, 19] do
      L := L.push (pr "word32" s!"word_lsl ({a}w : word32) {k}" (sx p (a <<< (k : UInt32))))
      L := L.push (pr "word32" s!"word_lsr ({a}w : word32) {k}" (sx p (a >>> (k : UInt32))))
    for b in w32 do
      L := L.push (pr "word32" s!"word_xor ({a}w : word32) {b}w" (sx p (a ^^^ b)))
      L := L.push (pr "word32" s!"word_or ({a}w : word32) {b}w" (sx p (a ||| b)))
      L := L.push (pr "word32" s!"({a}w : word32) * {b}w + 3864292196w" (sx p (a * b + 3864292196)))
  for n in [0, 1, 18446744073709551615, 18446744073709551616, 18446744073709551617, 36893488147419103233] do
    L := L.push (pr "word64" s!"(n2w {n} : word64)" (sx p (UInt64.ofNat n)))
  -- option / pair / hash map
  for l in ls do
    L := L.push (pr "option" s!"OPTION_MAP (\\x. x + 1) (oEL 1 {hl l})" (sx p ((l[1]?).map (· + 1))))
    L := L.push (pr "option" s!"IS_SOME (oEL 2 {hl l})" (sx p (l[2]?).isSome))
  L := L.push (pr "option" "FST (3, 4)" (sx p (3 : Nat)))
  L := L.push (pr "option" "SND (3, 4)" (sx p (4 : Nat)))
  let hm0 : Std.HashMap Nat Nat := {}
  let hm1 := hm0.insert 1 2
  let hm2 := (hm1.insert 3 4).insert 1 9
  for k in [1, 3, 5] do
    L := L.push (pr "hashmap" s!"FLOOKUP (FEMPTY : num |-> num) {k}" (sx p (hm0[k]?)))
    L := L.push (pr "hashmap" s!"FLOOKUP ((FEMPTY : num |-> num) |+ (1, 2)) {k}" (sx p (hm1[k]?)))
    L := L.push (pr "hashmap" s!"FLOOKUP ((((FEMPTY : num |-> num) |+ (1, 2)) |+ (3, 4)) |+ (1, 9)) {k}" (sx p (hm2[k]?)))
  return L
