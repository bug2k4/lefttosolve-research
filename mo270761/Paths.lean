import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic

/-!
Numerical and combinatorial parts of TorusLimits.md. The path count
relaxes the exclusion of every earlier neighborhood to the immediately
preceding one. The final inequality is the exact binomial tail comparison
for the prespecified test. Neither calculation proves the hypothesis (H).
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace TorusTest

abbrev Step := ℤ × ℤ

def moves : List Step :=
  [(2,-1),(2,0),(2,1),(-2,-1),(-2,0),(-2,1),
   (-1,2),(0,2),(1,2),(-1,-2),(0,-2),(1,-2)]

def outside (x y : ℤ) : Prop := x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y

/-- An axial step from the closed unit neighborhood to its exterior. -/
theorem exit_move (x y a b : ℤ) (h : ¬ outside x y)
    (step : (a = x ∧ (b = y+1 ∨ b = y-1)) ∨
            (b = y ∧ (a = x+1 ∨ a = x-1))) (e : outside a b) :
    (a,b) ∈ moves := by
  unfold outside at h e
  have form : ((a = 2 ∨ a = -2) ∧ (b = -1 ∨ b = 0 ∨ b = 1)) ∨
      ((b = 2 ∨ b = -2) ∧ (a = -1 ∨ a = 0 ∨ a = 1)) := by omega
  rcases form with ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    decide

def allowed (u v : Step) : Bool :=
  decide (2 ≤ (u.1+v.1).natAbs ∨ 2 ≤ (u.2+v.2).natAbs)

theorem allowed_iff (u v : Step) :
    allowed u v = true ↔ outside (u.1+v.1) (u.2+v.2) := by
  simp only [allowed, decide_eq_true_eq, outside]
  omega

def nextMoves (u : Step) := moves.filter (allowed u)

theorem choices : ∀ u ∈ moves, (nextMoves u).length = 9 := by
  decide +kernel

/-- Counts of walks allowing all but the immediate neighborhood return. -/
def walks : ℕ → Step → ℕ
  | 0, _ => 1
  | n+1, u => ((nextMoves u).map (walks n)).sum

lemma sum_same (f : Step → ℕ) (k : ℕ) (l : List Step) (h : ∀ v ∈ l, f v = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp),
        ih (fun v hv => h v (by simp [hv])), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem continuations (n : ℕ) : ∀ u ∈ moves, walks n u = 9 ^ n := by
  induction n with
  | zero => intro u _; rfl
  | succ n ih =>
    intro u hu
    rw [walks, sum_same (walks n) (9 ^ n) (nextMoves u) (fun v hv =>
      ih v (List.mem_filter.mp hv).1), choices u hu, Nat.pow_succ, Nat.mul_comm]

theorem prefix_count (n : ℕ) : (moves.map (walks n)).sum = 12 * 9 ^ n := by
  rw [sum_same _ _ _ (continuations n)]
  rfl

def tail (f : ℕ → ℕ) : ℕ :=
  ((List.range 9).map fun k => f k * 8 ^ (2048 - k)).sum

set_option exponentiation.threshold 4096 in
theorem test_error : tail (Nat.choose 2048) * 10^90 < 9^2048 := by
  have he : Nat.choose 2048 = fun k => Nat.descFactorial 2048 k / Nat.factorial k :=
    funext (Nat.choose_eq_descFactorial_div_factorial 2048)
  rw [he]
  decide +kernel

#print axioms exit_move
#print axioms allowed_iff
#print axioms choices
#print axioms prefix_count
#print axioms test_error
end TorusTest
