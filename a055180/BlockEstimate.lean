import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite estimate for the weighted counting argument in WaitingTimes.md.
The variables A, w, u correspond to alpha / L^2, r * t and L * sqrt (r * t / alpha).
The hypotheses include the prefix energy bounds. This file does not establish
those hypotheses for the sequence or take an asymptotic limit.

Developed for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace WaitingTimes
open Finset

/-- Nonpositive weighted prefix sums imply nonpositive unweighted sums if
the weights are positive and nondecreasing. -/
theorem removeWeights (w x : ℕ → ℝ) (N : ℕ) (hw : ∀ i, 0 < w i)
    (hmono : Monotone w)
    (h : ∀ k ≤ N, ∑ i ∈ range k, w i * x i ≤ 0) :
    ∑ i ∈ range N, x i ≤ 0 := by
  have aux (k : ℕ) (hk : k ≤ N) :
      w k * (∑ i ∈ range k, x i) ≤ ∑ i ∈ range k, w i * x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (Nat.le_of_succ_le hk)
      rw [sum_range_succ, sum_range_succ]
      have step : w k * ((∑ i ∈ range k, x i) + x k) ≤
          (∑ i ∈ range k, w i * x i) + w k * x k := by
        rw [mul_add]
        exact add_le_add prev le_rfl
      have bound := h (k + 1) hk
      rw [sum_range_succ] at bound
      have neg : (∑ i ∈ range k, x i) + x k ≤ 0 :=
        nonpos_of_mul_nonpos_right (step.trans bound) (hw k)
      exact (mul_le_mul_of_nonpos_right (hmono (Nat.le_succ k)) neg).trans step
  exact nonpos_of_mul_nonpos_right ((aux N le_rfl).trans (h N le_rfl)) (hw N)

/-- Tangency to a cubic with a separate loss M − G in each block. -/
theorem blockEstimate (A w u M G e : ℕ → ℝ) (N : ℕ)
    (hw : ∀ i, 0 < w i) (hmono : Monotone w)
    (ha : ∀ i, 0 ≤ A i) (hu : ∀ i, 0 ≤ u i) (hg : ∀ i, 0 ≤ G i)
    (ht : ∀ i, A i * u i ^ 2 = w i)
    (h : ∀ k ≤ N, (∑ i ∈ range k, A i * G i ^ 3) ≤
      ∑ i ∈ range k, w i * (M i + e i)) :
    (∑ i ∈ range N, M i) ≤
      ∑ i ∈ range N, (u i + 3 / 2 * (M i - G i) + e i / 2) := by
  let rhs (i : ℕ) := u i + 3 / 2 * (M i - G i) + e i / 2
  let x (i : ℕ) := M i - rhs i
  have tangent (i : ℕ) :
      w i * (M i + e i) + 2 * (w i * x i) ≤ A i * G i ^ 3 := by
    have pos := mul_nonneg (mul_nonneg (ha i) (sq_nonneg (G i - u i)))
      (add_nonneg (hg i) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hu i)))
    dsimp [x, rhs]
    rw [← ht i]
    linarith only [pos]
  have pre (k : ℕ) (hk : k ≤ N) : (∑ i ∈ range k, w i * x i) ≤ 0 := by
    have key := (sum_le_sum (s := range k) (fun i _ => tangent i)).trans (h k hk)
    rw [sum_add_distrib, ← mul_sum] at key
    linarith only [key]
  have res := removeWeights w x N hw hmono pre
  change (∑ i ∈ range N, (M i - rhs i)) ≤ 0 at res
  rw [sum_sub_distrib] at res
  exact sub_nonpos.mp res

#print axioms WaitingTimes.blockEstimate
end WaitingTimes
