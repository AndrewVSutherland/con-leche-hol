import Lean
import ConLeche
open ConLeche
/-! The class instances that the probe expressions of Probes3.lean resolve to, printed with `pp.explicit` (regen.sh: golden/INSTANCES_PROBES.txt).
    To be compared with the instances at which the checker uses the same constants (instances.py: INSTANCES_CHECKER.txt): several entries of
    coremap3.py look at the type or the monad only, not at the instance argument. -/
abbrev SE := StateT Nat (Except Nat)
set_option pp.explicit true
#check fun (o : Option Nat) (f : Nat → Option Nat) => (bind o f : Option Nat)
#check fun (a : Nat) => (pure a : Option Nat)
#check fun (x : Except Nat Nat) (f : Nat → Except Nat Nat) => (bind x f : Except Nat Nat)
#check fun (a : Nat) => (pure a : Except Nat Nat)
#check fun (a : Nat) => (throw a : Except Nat Nat)
#check fun (x : SE Nat) (f : Nat → SE Nat) => (bind x f : SE Nat)
#check fun (a : Nat) => (pure a : SE Nat)
#check fun (a : Nat) => (throw a : SE Nat)
#check (get : SE Nat)
#check fun (f : Nat → Nat × Nat) => (modifyGet f : SE Nat)
#check fun (f : Nat → Nat) => (modify f : SE PUnit)
#check fun (f : Nat → Nat) (o : Option Nat) => (f <$> o : Option Nat)
#check fun (b : Bool) => (guard (b = true) : Option Unit)
#check fun (f : Nat → Option Nat) (l : List Nat) => List.mapM (m := Option) f l
#check fun (f : Nat → SE Nat) (l : List Nat) => List.mapM (m := SE) f l
#check fun (f : Nat → Except Nat PUnit) (l : List Nat) => List.forM (m := Except Nat) l f
#check fun (f : Nat → Option (Option Nat)) (l : List Nat) => List.filterMapM (m := Option) f l
#check fun (f : Nat → Nat → Except Nat Nat) (i : Nat) (l : Array Nat) => Array.foldlM (m := Except Nat) f i l
#check fun (a b : List Nat) => a ++ b
#check fun (a b : Array Nat) => a ++ b
#check fun (a : Array Nat) (b : List Nat) => a ++ b
#check fun (a b : String) => a ++ b
#check fun (a b : Nat) => (decide (a ≤ b), decide (a < b))
#check fun (a b : Int) => (decide (a ≤ b), decide (a < b))
#check fun (a b : UInt32) => (decide (a ≤ b), decide (a < b))
#check fun (a b : UInt64) => (decide (a ≤ b), decide (a < b))
#check fun (l : List Nat) => l.sum
#check fun (s p : String) => s.startsWith p
#check fun (l : Array NestKey) (a : NestKey) => l.contains a
#check fun (l : List Name) => l.eraseDups
#check fun (m : Std.HashMap Name Nat) => (m.size, m.isEmpty)
#check fun (m : Std.HashMap (Expr × List Expr × Nat) Nat) => m.size
#check fun (m : Std.HashSet Expr) (e : Expr) => (m.contains e, m.insert e)
#check fun (m : Std.HashSet Name) (e : Name) => (m.contains e, m.insert e)
#check fun (m : Std.HashMap Name (Array Name)) (k : Name) => m.getD k #[]
#check fun (n : Name) (l : List Name) (k : Nat) (b : Bool) (s : String) => (toString n, toString l, toString k, toString b, toString s)
#check (∅ : Std.HashMap Nat Nat)
#check (∅ : Std.HashSet Name)
#check fun (xs : Array Nat) (i : Nat) (h : i < xs.size) => xs[i]
#check fun (xs : List Nat) (i : Nat) (h : i < xs.length) => xs[i]
