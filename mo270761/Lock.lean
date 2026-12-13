import Mathlib.Data.Bool.Basic

/-!
The four corners are v,w,z,u in cyclic order. Normalize the old color
of v to false, the new one to true. Between the last supporting flip
of w and the flip of v the pair (v,w) is fixed at (false,true).
The other inputs to u and z are arbitrary at each step.
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace SquareLock

def vote (old a b c d : Bool) : Bool :=
  decide (3 ≤ old.toNat + a.toNat + b.toNat + c.toNat + d.toNat)

/-- The last supporting switch of w forces both diagonals. -/
theorem first : ∀ a b c : Bool,
    vote false false a b c = true → a = true ∧ b = true := by
  decide +kernel

/-- At the final switch of v at least one perpendicular neighbor supports. -/
theorem last : ∀ a b c : Bool,
    vote false true a b c = true → a = true ∨ b = true := by
  decide +kernel

/-- Projection of the intervening updates onto one pair (u,z).
Updates outside the pair require no step in this projection. -/
inductive During : Bool → Bool → Prop
  | start (u : Bool) : During u true
  | atU {u z : Bool} (h : During u z) (a b : Bool) :
      During (vote u false z a b) z
  | atZ {u z : Bool} (h : During u z) (a b : Bool) :
      During u (vote z true u a b)

theorem invariant {u z : Bool} (h : During u z) : u = true → z = true := by
  induction h with
  | start => simp
  | @atU u z h a b ih =>
    revert ih
    clear h
    revert b a z u
    decide +kernel
  | @atZ u z h a b ih =>
    revert ih
    clear h
    revert b a z u
    decide +kernel

/-- Either side completes a monochromatic square upon the flip of v. -/
theorem completion {u z u' z' c : Bool}
    (h : During u z) (h' : During u' z')
    (hv : vote false true u u' c = true) :
    (u = true ∧ z = true) ∨ (u' = true ∧ z' = true) := by
  rcases last u u' c hv with hu | hu'
  · exact Or.inl ⟨hu, invariant h hu⟩
  · exact Or.inr ⟨hu', invariant h' hu'⟩

/-- Stability at any vertex with two matching neighbors. -/
theorem permanent : ∀ u a b : Bool, vote u u u a b = u := by
  decide +kernel

#print axioms first
#print axioms last
#print axioms invariant
#print axioms completion
#print axioms permanent
end SquareLock
