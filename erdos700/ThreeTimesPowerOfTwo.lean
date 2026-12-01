/-
Copyright 2026 bug2k4. Licensed under the Apache License, Version 2.0.
AI-assisted formalization by OpenAI Codex with GPT-6.2 Sol.
Source problem: Erdős and Szekeres (1978), p. 98, equation (7).
This file proves an infinite subfamily of the prime-power-divisor question.
-/
import FormalConjectures.ErdosProblems.«700»

/-! # The subfamily `n = 3 * 2^a` of Erdős problem 700, prime-power variant -/

namespace LeftToSolve.Erdos700

/-- Doubling `3 * 2^t` produces carries at positions `t + 1` and `t + 2`. -/
theorem four_dvd_choose_six_three_pow (t : ℕ) :
    4 ∣ (6 * 2 ^ t).choose (3 * 2 ^ t) := by
  let x : ℕ := 2 ^ t
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow1 : (2 : ℕ) ^ (t + 1) = 2 * x := by
    rw [pow_add]
    exact Nat.mul_comm x 2
  have hpow2 : (2 : ℕ) ^ (t + 2) = 4 * x := by
    rw [pow_add]
    exact Nat.mul_comm x 4
  have hpow3 : (2 : ℕ) ^ (t + 3) = 8 * x := by
    rw [pow_add]
    exact Nat.mul_comm x 8
  have hlog : Nat.log 2 (3 * x + 3 * x) < t + 3 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    rw [hpow3]
    omega
  let carries := (Finset.Ico 1 (t + 3)).filter fun i =>
    (2 : ℕ) ^ i ≤ 3 * x % 2 ^ i + 3 * x % 2 ^ i
  have hfirst : t + 1 ∈ carries := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod : 3 * x % (2 * x) = x := calc
      3 * x % (2 * x) = (x + 2 * x) % (2 * x) := by
        rw [show 3 * x = x + 2 * x by omega]
      _ = x % (2 * x) := Nat.add_mod_right _ _
      _ = x := Nat.mod_eq_of_lt (by omega)
    rw [hpow1, hmod]
    omega
  have hsecond : t + 2 ∈ carries := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod : 3 * x % (4 * x) = 3 * x := Nat.mod_eq_of_lt (by omega)
    rw [hpow2, hmod]
    omega
  have hcount : 2 ≤ carries.card := by
    calc
      2 = ({t + 1, t + 2} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
      _ ≤ carries.card := Finset.card_le_card (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hfirst
        · rcases Finset.mem_singleton.mp hi with rfl
          exact hsecond)
  have hfactor : 2 ≤ ((3 * x + 3 * x).choose (3 * x)).factorization 2 := by
    rw [Nat.factorization_choose' Nat.prime_two hlog]
    exact hcount
  change (2 : ℕ) ^ 2 ∣ (6 * x).choose (3 * x)
  rw [show 6 * x = 3 * x + 3 * x by omega]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (by omega))).mpr hfactor

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

/-- Every candidate gcd restricts the possible indices through this divisibility. -/
theorem dvd_index_mul_gcd_choose (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    n ∣ k * Nat.gcd n (n.choose k) := by
  have key := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at key
  have hc : n ∣ k * n.choose k := ⟨_, (Nat.mul_comm _ _).trans key.symm⟩
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd (dvd_mul_left n k) hc

/-- A candidate gcd at most two can arise only at the central index. -/
theorem central_of_gcd_choose_le_two {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n / 2)
    (hg : Nat.gcd n (n.choose k) ≤ 2) : n = 2 * k := by
  have hn : 0 < n := by omega
  have hpos := Nat.gcd_pos_of_pos_left (n.choose k) hn
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < k) hpos)
    (dvd_index_mul_gcd_choose n k hn (by omega))
  have hub := Nat.mul_le_mul_left k hg
  omega

theorem gcd_witness_le_three (a : ℕ) :
    Nat.gcd (3 * 2 ^ a) ((3 * 2 ^ a).choose (2 ^ a)) ≤ 3 := by
  have h : ((2 ^ a * 3).choose (2 ^ a * 1)) ≡ (3 : ℕ).choose 1 [MOD 2] :=
    Choose.choose_pow_mul_pow_mul_modEq_choose_nat
  have hodd : ¬2 ∣ (3 * 2 ^ a).choose (2 ^ a) := by
    change (2 ^ a * 3).choose (2 ^ a * 1) % 2 = 3 % 2 at h
    rw [mul_one, mul_comm (2 ^ a) 3] at h
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at h
    omega
  have hcop := Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  calc
    Nat.gcd (3 * 2 ^ a) _ = Nat.gcd (2 ^ a * 3) _ := by rw [mul_comm 3]
    _ = Nat.gcd 3 _ := Nat.Coprime.gcd_mul_left_cancel 3 hcop
    _ ≤ 3 := Nat.gcd_le_left _ (by decide)

/-- Given the two central carries, the upper witness realizes the minimum. -/
theorem f_three_mul_pow_of_central (t : ℕ)
    (hc : 4 ∣ (6 * 2 ^ (t + 1)).choose (3 * 2 ^ (t + 1))) :
    _root_.Erdos700.f (3 * 2 ^ (t + 2)) = 3 := by
  let n := 3 * 2 ^ (t + 2)
  have ht : 0 < (2 : ℕ) ^ t := by positivity
  have hpow : (2 : ℕ) ^ (t + 2) = 2 ^ t * 4 := by norm_num [pow_add]
  have hk : 1 < (2 : ℕ) ^ (t + 2) := by omega
  have hr : 2 ^ (t + 2) ≤ n / 2 := by dsimp [n]; omega
  apply le_antisymm ((_root_.Erdos700.f_le n _ hk hr).trans (gcd_witness_le_three _))
  have hne : (_root_.Erdos700.fSet n).Nonempty := ⟨_, _root_.Erdos700.f_mem n _ hk hr⟩
  obtain ⟨k, hk1, hk2, he⟩ := Nat.sInf_mem hne
  change 3 ≤ sInf (_root_.Erdos700.fSet n)
  rw [he]
  by_contra! hsmall
  have hcentral := central_of_gcd_choose_le_two hk1 hk2 (by omega)
  have hn : n = 6 * 2 ^ (t + 1) := by dsimp [n]; rw [hpow, pow_succ]; omega
  have hki : k = 3 * 2 ^ (t + 1) := by omega
  have hn4 : 4 ∣ n := ⟨3 * 2 ^ t, by dsimp [n]; rw [hpow]; ring⟩
  have hc4 : 4 ∣ n.choose k := by rwa [hn, hki]
  have hgpos := Nat.gcd_pos_of_pos_left (n.choose k) (by omega : 0 < n)
  have := Nat.le_of_dvd hgpos (Nat.dvd_gcd hn4 hc4)
  omega

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

private theorem four_le_two_pow_add_two (t : ℕ) : 4 ≤ (2 : ℕ) ^ (t + 2) := by
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  rw [pow_add]
  change 4 ≤ (2 : ℕ) ^ t * 4
  omega

/-- The prime-power components of `3 * 2^(t+2)` are `3` and `2^(t+2)`. -/
theorem largest_prime_power_three_mul_two_pow (t : ℕ) :
    _root_.Erdos700.Q (3 * 2 ^ (t + 2)) = 2 ^ (t + 2) := by
  have hpow : (2 : ℕ) ^ (t + 2) ≠ 0 := by positivity
  have hthree : (3 : ℕ) ≠ 0 := by decide
  have htwo_in_three : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hthree_in_pow : ((2 : ℕ) ^ (t + 2)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hval_two : (3 * 2 ^ (t + 2)).factorization 2 = t + 2 := by
    simp only [Nat.factorization_mul hthree hpow, Finsupp.add_apply, htwo_in_three,
      Nat.factorization_pow_self Nat.prime_two, zero_add]
  have hval_three : (3 * 2 ^ (t + 2)).factorization 3 = 1 := by
    simp only [Nat.factorization_mul hthree hpow, Finsupp.add_apply,
      Nat.prime_three.factorization_self, hthree_in_pow, add_zero]
  have hpow_factors : ((2 : ℕ) ^ (t + 2)).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two
  have hle : (3 : ℕ) ≤ 2 ^ (t + 2) := by
    have := four_le_two_pow_add_two t
    omega
  unfold _root_.Erdos700.Q
  simp only [Nat.primeFactors_mul hthree hpow, Nat.prime_three.primeFactors,
    hpow_factors, Finset.sup_union, Finset.sup_singleton, hval_two, hval_three, pow_one]
  exact sup_eq_right.mpr hle

theorem three_mul_two_pow_composite (t : ℕ) :
    ¬ (3 * 2 ^ (t + 2)).Prime ∧ 1 < 3 * 2 ^ (t + 2) := by
  have hpow := four_le_two_pow_add_two t
  exact ⟨Nat.not_prime_mul (by decide) (by omega), by omega⟩

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

/-- Every `3 * 2^a` with `a ≥ 2` belongs to the family sought in the
prime-power version of Erdős problem 700. -/
theorem three_mul_two_pow_hit (a : ℕ) (ha : 2 ≤ a) :
    let n := 3 * 2 ^ a
    ¬ n.Prime ∧ 1 < n ∧ _root_.Erdos700.f n = 3 ∧ _root_.Erdos700.f n = n / _root_.Erdos700.Q n := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 2 := ⟨a - 2, by omega⟩
  dsimp only
  have hf := f_three_mul_pow_of_central t (four_dvd_choose_six_three_pow (t + 1))
  obtain ⟨hnp, hgt⟩ := three_mul_two_pow_composite t
  refine ⟨hnp, hgt, hf, ?_⟩
  rw [hf, largest_prime_power_three_mul_two_pow, Nat.mul_div_cancel _ (by positivity)]

end LeftToSolve.Erdos700
