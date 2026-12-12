import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Finite algebraic part of the layer comparison for MO 393807.
The data-processing and noise estimates are hypotheses, not formalized here.
For bug2k4, OpenAI Codex with GPT-6.3 Astra.
-/

namespace LayerMixing
open Finset

/-- A nonincreasing sequence of marginal gains gives a nonincreasing mean. -/
theorem moveMass (D : ℕ → ℝ) (hz : D 0 = 0)
    (hd : ∀ i j : ℕ, i ≤ j → D (j+1) - D j ≤ D (i+1) - D i)
    (j : ℕ) : (j : ℝ) * D (j+1) ≤ ((j : ℝ)+1) * D j := by
  have h := sum_le_sum (s := range j)
    (fun i hi => hd i j (mem_range.mp hi).le)
  rw [sum_range_sub D, hz, sub_zero, sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-- Switch columns in order. With other contributions held fixed, the
old and new marginal gains are x and y. With earlier columns absent, the
old gain is z. F and G are the old and new entropies, B the baseline. -/
theorem compare (x y z : ℕ → ℝ) (k : ℕ) (u v F G B : ℝ) (hvu : v ≤ u)
    (one : ∀ i < k, v * y i ≤ u * x i)
    (drop : ∀ i < k, x i ≤ z i)
    (switch : G - F = ∑ i ∈ range k, (y i - x i))
    (chain : F - B = ∑ i ∈ range k, z i) :
    v * (G - B) ≤ u * (F - B) := by
  have h : v * (G - F) ≤ (u - v) * (F - B) := by
    rw [switch, chain, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have lt := mem_range.mp hi
    have a := mul_le_mul_of_nonneg_left (drop i lt) (sub_nonneg.mpr hvu)
    linarith only [a, one i lt]
  linarith

/-- Weighted stage gains telescope. The terminal term accounts for the
mass that has not been moved. -/
theorem telescope (u F R err : ℕ → ℝ) (L : ℕ)
    (step : ∀ i < L, u (i+1) * F (i+1) + (u i - u (i+1)) * R i ≤
      u i * F i + err i)
    (last : u L * R L ≤ u L * F L + err L) :
    (∑ i ∈ range L, (u i - u (i+1)) * R i) + u L * R L ≤
      u 0 * F 0 + (∑ i ∈ range (L+1), err i) := by
  have aux (i : ℕ) (hi : i < L) :
      (u i - u (i+1)) * R i ≤
        (u i * F i - u (i+1) * F (i+1)) + err i := by
    linarith only [step i hi]
  have h := sum_le_sum (s := range L) (fun i hi => aux i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub' (fun i => u i * F i)] at h
  rw [sum_range_succ err]
  linarith

/-- Exact rational comparison for the integer upper certificate. -/
theorem threshold : (117619275 : Nat) * 57056 < 67108864 * 100000 := by decide

#print axioms LayerMixing.moveMass
#print axioms LayerMixing.compare
#print axioms LayerMixing.telescope
#print axioms LayerMixing.threshold
end LayerMixing
