open ConLeche

/-! The quantifier-free, structurally recursive `Prop`-valued definitions (Expr.fvarsBelow, Expr.WScoped, Term.bvarsBelow, Verify.PinCopy) are
    evaluated through `Decidable` instances written here; each instance is a PROOF-carrying decision of exactly the original Prop (isTrue/isFalse
    cannot disagree with it), so `decide` returns the Prop's truth value.  HOL side: EVAL of the HOL predicate to T/F. -/
def decFvarsBelow (d : Nat) : (e : Expr) → Decidable (Expr.fvarsBelow d e)
  | .bvar _ => isTrue trivial
  | .sort _ => isTrue trivial
  | .const .. => isTrue trivial
  | .lit _ => isTrue trivial
  | .fvar idx _ => inferInstanceAs (Decidable (idx < d))
  | .app f a => have := decFvarsBelow d f; have := decFvarsBelow d a; inferInstanceAs (Decidable (Expr.fvarsBelow d f ∧ Expr.fvarsBelow d a))
  | .lam ty b => have := decFvarsBelow d ty; have := decFvarsBelow d b; inferInstanceAs (Decidable (Expr.fvarsBelow d ty ∧ Expr.fvarsBelow d b))
  | .forallE ty b => have := decFvarsBelow d ty; have := decFvarsBelow d b; inferInstanceAs (Decidable (Expr.fvarsBelow d ty ∧ Expr.fvarsBelow d b))
  | .letE ty v b => have := decFvarsBelow d ty; have := decFvarsBelow d v; have := decFvarsBelow d b
                    inferInstanceAs (Decidable (Expr.fvarsBelow d ty ∧ Expr.fvarsBelow d v ∧ Expr.fvarsBelow d b))
  | .proj _ _ e => have := decFvarsBelow d e; inferInstanceAs (Decidable (Expr.fvarsBelow d e))

def decWScoped : (d : Nat) → (e : Expr) → Decidable (Expr.WScoped d e)
  | d, .fvar idx ty => by
      have := decWScoped idx ty
      rw [Expr.WScoped]; exact inferInstance
  | d, .app f a => by
      have := decWScoped d f; have := decWScoped d a
      rw [Expr.WScoped]; exact inferInstance
  | d, .lam ty b => by
      have := decWScoped d ty; have := decWScoped d b
      rw [Expr.WScoped]; exact inferInstance
  | d, .forallE ty b => by
      have := decWScoped d ty; have := decWScoped d b
      rw [Expr.WScoped]; exact inferInstance
  | d, .letE ty v b => by
      have := decWScoped d ty; have := decWScoped d v; have := decWScoped d b
      rw [Expr.WScoped]; exact inferInstance
  | d, .proj _ _ e => by
      have := decWScoped d e
      rw [Expr.WScoped]; exact inferInstance
  | _, .bvar _ => by rw [Expr.WScoped]; exact isTrue trivial
  | _, .sort _ => by rw [Expr.WScoped]; exact isTrue trivial
  | _, .const .. => by rw [Expr.WScoped]; exact isTrue trivial
  | _, .lit _ => by rw [Expr.WScoped]; exact isTrue trivial

def decBvarsBelow : (n : Nat) → (t : Term.Term) → Decidable (Term.Term.bvarsBelow n t)
  | n, .bvar i => inferInstanceAs (Decidable (i < n))
  | _, .sort _ => isTrue trivial
  | _, .const _ _ => isTrue trivial
  | n, .app f a => have := decBvarsBelow n f; have := decBvarsBelow n a; inferInstanceAs (Decidable (Term.Term.bvarsBelow n f ∧ Term.Term.bvarsBelow n a))
  | n, .lam A b => have := decBvarsBelow n A; have := decBvarsBelow (n + 1) b; inferInstanceAs (Decidable (Term.Term.bvarsBelow n A ∧ Term.Term.bvarsBelow (n + 1) b))
  | n, .pi A b => have := decBvarsBelow n A; have := decBvarsBelow (n + 1) b; inferInstanceAs (Decidable (Term.Term.bvarsBelow n A ∧ Term.Term.bvarsBelow (n + 1) b))
  | n, .letE v b => have := decBvarsBelow n v; have := decBvarsBelow (n + 1) b; inferInstanceAs (Decidable (Term.Term.bvarsBelow n v ∧ Term.Term.bvarsBelow (n + 1) b))
  | n, .eqE a b => have := decBvarsBelow n a; have := decBvarsBelow n b; inferInstanceAs (Decidable (Term.Term.bvarsBelow n a ∧ Term.Term.bvarsBelow n b))
  | n, .fst e => have := decBvarsBelow n e; inferInstanceAs (Decidable (Term.Term.bvarsBelow n e))
  | n, .snd e => have := decBvarsBelow n e; inferInstanceAs (Decidable (Term.Term.bvarsBelow n e))
  | _, .prf => isTrue trivial

instance (d : Nat) (e : Expr) : Decidable (Expr.fvarsBelow d e) := decFvarsBelow d e
instance (d : Nat) (e : Expr) : Decidable (Expr.WScoped d e) := decWScoped d e
instance (n : Nat) (t : Term.Term) : Decidable (Term.Term.bvarsBelow n t) := decBvarsBelow n t
instance (ci pin : ConstantInfo) : Decidable (Verify.PinCopy ci pin) :=
  inferInstanceAs (Decidable (ci = pin.atLps ci.toConstantVal.levelParams ∧ ci.toConstantVal.levelParams.Nodup ∧
    ci.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length))

def allCasesP (fx : Fx) (p : Pool) : Lines := Id.run do
  let es := fx.es.toList
  let envs := fx.envs.toList.map (·.2)
  let cis : List ConstantInfo := (envs.flatMap fun e => e.consts).eraseDups
  let cisM := stridel cis 24
  let mut L : Lines := #[]
  L := L ++ L2 p (hn "Expr.fvarsBelow") (fun d e => decide (Expr.fvarsBelow d e)) (cross [0, 1, 2, 3, 40001] es)
  L := L ++ L2 p (hn "Expr.WScoped") (fun d e => decide (Expr.WScoped d e)) (cross [0, 1, 2, 3, 40001] es)
  L := L ++ L2 p (hn "Term.Term.bvarsBelow") (fun n t => decide (Term.Term.bvarsBelow n t)) (cross [0, 1, 2, 5] (termPool))
  L := L ++ L2 p (hn "Verify.PinCopy") (fun a b => decide (Verify.PinCopy a b)) ((cross cisM cisM) ++ (cisM.map fun c => (c, c)) ++ (cisM.map fun c => (c.atLps [nameU, nameV, nameW], c)))
  return L
