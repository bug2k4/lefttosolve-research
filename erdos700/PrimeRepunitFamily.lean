/-
Copyright 2026 bug2k4. Licensed under the Apache License, Version 2.0.
AI-assisted formalization by OpenAI Codex with GPT-6.2 Sol.
-/
import FormalConjectures.ErdosProblems.«700»

/-! # Prime repunits in the prime-power version of Erdős problem 700

The upper witnesses are from Erdős and Szekeres (1978), equation (7). The digit
folding follows Clokie et al., "Computational Aspects of Sturdy and Flimsy
Numbers", Theorem 5. We pair the folded residues and apply Legendre's formula.
-/

namespace LeftToSolve.Erdos700

/-- Kummer's digit-sum identity stated additively over the naturals. -/
theorem sub_one_mul_factorization_choose_add_digit_sum {b n k : ℕ}
    (hb : b.Prime) (hk : k ≤ n) :
    (b - 1) * (n.choose k).factorization b + (b.digits n).sum =
      (b.digits k).sum + (b.digits (n - k)).sum := by
  have hchoose := Nat.choose_ne_zero hk
  have hfactorial := Nat.factorial_ne_zero k
  have hremaining := Nat.factorial_ne_zero (n - k)
  have hfactor := congrArg (fun m : ℕ => m.factorization b)
    (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.factorization_mul (mul_ne_zero hchoose hfactorial) hremaining,
    Nat.factorization_mul hchoose hfactorial, Finsupp.add_apply] at hfactor
  have hscaled := congrArg (fun m : ℕ => (b - 1) * m) hfactor
  simp only [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hb] at hscaled
  have hn := Nat.digit_sum_le b n
  have hkDigits := Nat.digit_sum_le b k
  have hremainingDigits := Nat.digit_sum_le b (n - k)
  omega

/-- The sum of base-`b` digits is subadditive when `b` is prime. -/
theorem digit_sum_add_le {b : ℕ} (hb : b.Prime) (x y : ℕ) :
    (b.digits (x + y)).sum ≤ (b.digits x).sum + (b.digits y).sum := by
  have h := sub_one_mul_factorization_choose_add_digit_sum
    (n := x + y) (k := x) hb (by omega)
  rw [show x + y - x = y by omega] at h
  omega

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

private theorem digit_sum_low_high {b r u v : ℕ} (hb : 1 < b) (hu : 0 < u)
    (hv : v < b ^ r) :
    (b.digits (v + b ^ r * u)).sum = (b.digits v).sum + (b.digits u).sum := by
  have hlen : (b.digits v).length ≤ r := by
    by_contra! h
    exact (not_le_of_gt hv) ((Nat.lt_digits_length_iff hb v).mp h)
  have hpad : (b.digits v).length + (r - (b.digits v).length) = r := by omega
  have hdigits := Nat.digits_append_zeroes_append_digits
    (k := r - (b.digits v).length) (m := u) (n := v) hb hu
  rw [hpad] at hdigits
  simpa [List.sum_append] using congrArg (fun l : List ℕ => l.sum) hdigits.symm

/-- The positive representative modulo `b^r - 1` minimizes the base-`b` digit sum. -/
theorem digit_sum_positive_modEq_le {b r x y : ℕ} (hb : b.Prime) (hr : 0 < r)
    (hsub : ∀ u v : ℕ, (b.digits (u + v)).sum ≤ (b.digits u).sum + (b.digits v).sum)
    (hx : 0 < x) (hy : 0 < y) (hy_le : y ≤ b ^ r - 1)
    (hxy : x ≡ y [MOD b ^ r - 1]) : (b.digits y).sum ≤ (b.digits x).sum := by
  have hpow : 1 < b ^ r := Nat.one_lt_pow (Nat.ne_of_gt hr) hb.one_lt
  have hpos : 0 < b ^ r := by omega
  have hbase : b ^ r ≡ 1 [MOD b ^ r - 1] := by
    calc
      b ^ r = 1 + (b ^ r - 1) := by omega
      _ ≡ 1 [MOD b ^ r - 1] := Nat.add_modEq_right
  revert hx hxy
  induction x using Nat.strong_induction_on with
  | _ x ih =>
      intro hx hxy
      by_cases hsmall : x ≤ b ^ r - 1
      · have hle : x ≤ y := hxy.le_of_lt_add (by omega)
        have hge : y ≤ x := hxy.symm.le_of_lt_add (by omega)
        simpa only [le_antisymm hle hge] using (le_rfl : (b.digits y).sum ≤ (b.digits y).sum)
      · let u := x / b ^ r
        let v := x % b ^ r
        have hu : 0 < u := Nat.div_pos (by omega) hpos
        have hv : v < b ^ r := Nat.mod_lt x hpos
        have hsplit : v + b ^ r * u = x := Nat.mod_add_div x (b ^ r)
        have hdrop : v + u < x := by
          calc
            v + u = v + 1 * u := by rw [one_mul]
            _ < v + b ^ r * u := Nat.add_lt_add_left (mul_lt_mul_of_pos_right hpow hu) v
            _ = x := hsplit
        have hfold : x ≡ v + u [MOD b ^ r - 1] := by
          calc
            x = v + b ^ r * u := hsplit.symm
            _ ≡ v + 1 * u [MOD b ^ r - 1] := (hbase.mul_right u).add_left v
            _ = v + u := by rw [one_mul]
        have hvu : 0 < v + u := hu.trans_le (Nat.le_add_left u v)
        calc
          (b.digits y).sum ≤ (b.digits (v + u)).sum :=
            ih (v + u) hdrop hvu (hfold.symm.trans hxy)
          _ ≤ (b.digits v).sum + (b.digits u).sum := hsub v u
          _ = (b.digits (v + b ^ r * u)).sum := (digit_sum_low_high hb.one_lt hu hv).symm
          _ = (b.digits x).sum := congrArg (fun z => (b.digits z).sum) hsplit

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

/-- The length-r base-b numeral whose digits are all one. -/
def repunit (b r : ℕ) : ℕ := ∑ i ∈ Finset.range r, b ^ i

theorem repunit_succ (b r : ℕ) : repunit b (r + 1) = b * repunit b r + 1 :=
  geom_sum_succ

theorem repunit_pos {b r : ℕ} (hr : 0 < r) : 0 < repunit b r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [repunit_succ]
  omega

theorem repunit_mul_pred {b : ℕ} (hb : 1 < b) (r : ℕ) :
    repunit b r * (b - 1) = b ^ r - 1 :=
  geom_sum_mul_of_one_le (by omega) r

theorem sum_digits_repdigit {b c : ℕ} (hb : 1 < b) (hc : 0 < c) (hcb : c < b) (r : ℕ) :
    (b.digits (repunit b r * c)).sum = r * c := by
  induction r with
  | zero => simp [repunit]
  | succ r ih =>
    rw [repunit_succ, show (b * repunit b r + 1) * c = c + b * (repunit b r * c) by ring,
      Nat.digits_add b hb c _ hcb (Or.inl hc.ne'), List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Positive representatives for the two multipliers of the repunit. -/
theorem exists_paired_residues {b a j : ℕ} (hb : 1 < b) (hj : 0 < j) (hlt : j < b ^ a) :
    ∃ c, 0 < c ∧ c < b ∧ j ≡ c [MOD b - 1] ∧ b ^ a - j ≡ b - c [MOD b - 1] := by
  let c := (j - 1) % (b - 1) + 1
  have hrem := Nat.mod_lt (j - 1) (by omega : 0 < b - 1)
  have hc : 0 < c := by dsimp [c]; omega
  have hcb : c < b := by dsimp [c]; omega
  have hjc : j ≡ c [MOD b - 1] := by
    simpa [c, Nat.sub_add_cancel hj] using ((Nat.mod_modEq (j - 1) (b - 1)).symm.add_right 1)
  have hb1 : b ≡ 1 [MOD b - 1] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).2 (dvd_refl _)).symm
  have hba : b ^ a ≡ 1 [MOD b - 1] := by simpa only [one_pow] using hb1.pow a
  exact ⟨c, hc, hcb, hjc, Nat.ModEq.sub hlt.le hcb.le (hba.trans hb1.symm) hjc⟩

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

theorem digit_bound_for_repunit_multiple {b r j c : ℕ} (hb : b.Prime) (hr : 0 < r)
    (hj : 0 < j) (hc : 0 < c) (hcb : c < b) (hres : j ≡ c [MOD b - 1]) :
    r * c ≤ (b.digits (repunit b r * j)).sum := by
  have hq := repunit_pos (b := b) hr
  have heq := repunit_mul_pred hb.one_lt r
  have hle : repunit b r * c ≤ b ^ r - 1 := by
    rw [← heq]
    exact Nat.mul_le_mul_left _ (by omega)
  have hres' : repunit b r * j ≡ repunit b r * c [MOD b ^ r - 1] := by
    rw [← heq]
    exact hres.mul_left' _
  have hd := digit_sum_positive_modEq_le hb hr (digit_sum_add_le hb)
    (Nat.mul_pos hq hj) (Nat.mul_pos hq hc) hle hres'
  rwa [sum_digits_repdigit hb.one_lt hc hcb] at hd

/-- Every interior index divisible by the repunit forces r base-b carries. -/
theorem pow_dvd_choose_repunit_index {b r a k : ℕ} (hb : b.Prime) (hr : 0 < r)
    (hk : 0 < k) (hlt : k < repunit b r * b ^ a) (hdiv : repunit b r ∣ k) :
    b ^ r ∣ (repunit b r * b ^ a).choose k := by
  let q := repunit b r
  have hq : 0 < q := repunit_pos hr
  obtain ⟨j, rfl⟩ := hdiv
  change 0 < q * j at hk
  change q * j < q * b ^ a at hlt
  have hj : 0 < j := by by_contra! hz; simp [show j = 0 by omega] at hk
  have hjlt : j < b ^ a := (Nat.mul_lt_mul_left hq).mp hlt
  obtain ⟨c, hc, hcb, hres, hres'⟩ := exists_paired_residues hb.one_lt hj hjlt
  have hd₁ := digit_bound_for_repunit_multiple (r := r) hb hr hj hc hcb hres
  have hd₂ := digit_bound_for_repunit_multiple (r := r) hb hr (by omega : 0 < b ^ a - j)
    (by omega : 0 < b - c) (by omega : b - c < b) hres'
  change r * c ≤ (b.digits (q * j)).sum at hd₁
  change r * (b - c) ≤ (b.digits (q * (b ^ a - j))).sum at hd₂
  have hn : (b.digits (q * b ^ a)).sum = r := by
    rw [Nat.mul_comm q, Nat.digits_base_pow_mul hb.one_lt hq, List.sum_append]
    simpa [q] using (sum_digits_repdigit hb.one_lt (by decide : 0 < 1) hb.one_lt r)
  have hf := sub_one_mul_factorization_choose_add_digit_sum hb hlt.le
  rw [hn, ← Nat.mul_sub] at hf
  have hs : r * b ≤ (b.digits (q * j)).sum + (b.digits (q * (b ^ a - j))).sum := by
    have := Nat.add_le_add hd₁ hd₂
    rwa [← Nat.mul_add, Nat.add_sub_of_le hcb.le] at this
  have hprod : (b - 1) * r ≤ (b - 1) * ((q * b ^ a).choose (q * j)).factorization b := by
    have hid : (b - 1) * r + r = r * b := by
      rw [← Nat.succ_mul, show (b - 1).succ = b by have := hb.pos; omega, Nat.mul_comm]
    omega
  apply (hb.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hlt.le)).mpr
  by_contra! hsmall
  exact (not_lt_of_ge hprod) (Nat.mul_lt_mul_of_pos_left hsmall (by have := hb.one_lt; omega))

end LeftToSolve.Erdos700

/-
Copyright 2026 bug2k4. Licensed under the Apache License, Version 2.0.
AI-assisted formalization by OpenAI Codex with GPT-6.2 Sol.
Source problem and upper-bound witnesses: Erdős and Szekeres (1978), p. 98, equation (7).
The divisibility hypothesis isolates the carry estimate used for repunits.
-/

namespace LeftToSolve.Erdos700

private theorem prime_not_dvd_choose_pow_mul {p m : ℕ} (a : ℕ)
    (hp : p.Prime) (hm : ¬ p ∣ m) : ¬ p ∣ (p ^ a * m).choose (p ^ a) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmod : (p ^ a * m).choose (p ^ a) ≡ m [MOD p] := by
    simpa only [mul_one, Nat.choose_one_right] using
      (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := a) (a := m) (b := 1) (p := p))
  exact fun hd => hm (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

/-- A carry bound at the multiples of `q` suffices to determine the minimum. -/
theorem f_prime_mul_prime_pow_of_carry {b q a r : ℕ}
    (hb : b.Prime) (hq : q.Prime) (ha : 0 < a) (hne : b ≠ q) (hq_le : q ≤ b ^ r)
    (hcarry : ∀ k, 0 < k → k < q * b ^ a → q ∣ k → b ^ r ∣ (q * b ^ a).choose k) :
    _root_.Erdos700.f (q * b ^ a) = min q (b ^ a) := by
  let n := q * b ^ a
  have hpow_pos : 0 < b ^ a := pow_pos hb.pos _
  have hn : 0 < n := Nat.mul_pos hq.pos hpow_pos
  have hpow_two : 2 ≤ b ^ a := by
    calc
      2 ≤ b := hb.two_le
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ a := Nat.pow_le_pow_right hb.pos ha
  have hq_mul : 2 * q ≤ n := by
    rw [Nat.mul_comm 2 q]
    exact Nat.mul_le_mul_left q hpow_two
  have hpow_mul : 2 * b ^ a ≤ n := Nat.mul_le_mul_right (b ^ a) hq.two_le
  have hq_range : q ≤ n / 2 := by omega
  have hpow_range : b ^ a ≤ n / 2 := by omega
  have hbq : ¬ b ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hb hq).mp hd)
  have hqb : ¬ q ∣ b := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hb).mp hd).symm
  have hqpow : ¬ q ∣ b ^ a := fun hd => hqb (hq.dvd_of_dvd_pow hd)

  have hb_choose : ¬ b ∣ n.choose (b ^ a) := by
    simpa only [n, Nat.mul_comm q (b ^ a)] using prime_not_dvd_choose_pow_mul a hb hbq
  have hq_choose : ¬ q ∣ n.choose q := by
    simpa only [n, pow_one] using prime_not_dvd_choose_pow_mul 1 hq hqpow
  have hf_q : _root_.Erdos700.f n ≤ q := by
    have hcop := Nat.Coprime.pow_left a (hb.coprime_iff_not_dvd.mpr hb_choose)
    calc
      _root_.Erdos700.f n ≤ Nat.gcd n (n.choose (b ^ a)) :=
        _root_.Erdos700.f_le n _ (by omega) hpow_range
      _ = Nat.gcd q (n.choose (b ^ a)) := Nat.Coprime.gcd_mul_right_cancel q hcop
      _ ≤ q := Nat.gcd_le_left _ hq.pos
  have hf_pow : _root_.Erdos700.f n ≤ b ^ a := by
    calc
      _root_.Erdos700.f n ≤ Nat.gcd n (n.choose q) :=
        _root_.Erdos700.f_le n _ hq.one_lt hq_range
      _ = Nat.gcd (b ^ a) (n.choose q) :=
        Nat.Coprime.gcd_mul_left_cancel (b ^ a) (hq.coprime_iff_not_dvd.mpr hq_choose)
      _ ≤ b ^ a := Nat.gcd_le_left _ hpow_pos

  apply le_antisymm (le_min hf_q hf_pow)
  have hnonempty : (_root_.Erdos700.fSet n).Nonempty :=
    ⟨_, _root_.Erdos700.f_mem n q hq.one_lt hq_range⟩
  obtain ⟨k, hk, hkn, he⟩ := Nat.sInf_mem hnonempty
  change min q (b ^ a) ≤ sInf (_root_.Erdos700.fSet n)
  rw [he]
  have hgcd_pos := Nat.gcd_pos_of_pos_left (n.choose k) hn
  have hq_dvd_n : q ∣ n := ⟨b ^ a, rfl⟩
  by_cases hqk : q ∣ k
  · have hcarry_k : b ^ r ∣ n.choose k := hcarry k (by omega) (by omega) hqk
    have hpow_dvd_n : b ^ a ∣ n := ⟨q, Nat.mul_comm q (b ^ a)⟩
    have hdvd : b ^ min a r ∣ Nat.gcd n (n.choose k) :=
      Nat.dvd_gcd ((Nat.pow_dvd_pow b (min_le_left a r)).trans hpow_dvd_n)
        ((Nat.pow_dvd_pow b (min_le_right a r)).trans hcarry_k)
    calc
      min q (b ^ a) ≤ b ^ min a r := by
        rcases le_total a r with har | hra
        · rw [min_eq_left har]
          exact min_le_right _ _
        · rw [min_eq_right hra]
          exact (min_le_left _ _).trans hq_le
      _ ≤ Nat.gcd n (n.choose k) := Nat.le_of_dvd hgcd_pos hdvd
  · have hidentity := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega : 0 < k)] at hidentity
    have hn_dvd : n ∣ k * n.choose k := ⟨_, (Nat.mul_comm _ _).trans hidentity.symm⟩
    have hdvd := (hq.dvd_mul.mp (hq_dvd_n.trans hn_dvd)).resolve_left hqk
    exact (min_le_left _ _).trans (Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd hq_dvd_n hdvd))

/-- The two prime-power components of this product are `q` and `b ^ a`. -/
theorem Q_prime_mul_prime_pow {b q a : ℕ}
    (hb : b.Prime) (hq : q.Prime) (ha : 0 < a) (hne : b ≠ q) :
    _root_.Erdos700.Q (q * b ^ a) = max q (b ^ a) := by
  have hpow_ne : b ^ a ≠ 0 := (pow_pos hb.pos _).ne'
  have hbq : ¬ b ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hb hq).mp hd)
  have hqb : ¬ q ∣ b := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hb).mp hd).symm
  have hqpow : ¬ q ∣ b ^ a := fun hd => hqb (hq.dvd_of_dvd_pow hd)
  have hfactor_b : (q * b ^ a).factorization b = a := by
    simp only [Nat.factorization_mul hq.ne_zero hpow_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hbq, Nat.factorization_pow_self hb, zero_add]
  have hfactor_q : (q * b ^ a).factorization q = 1 := by
    simp only [Nat.factorization_mul hq.ne_zero hpow_ne, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqpow, add_zero]
  have hpow_factors : (b ^ a).primeFactors = {b} := Nat.primeFactors_prime_pow ha.ne' hb
  unfold _root_.Erdos700.Q
  simp only [Nat.primeFactors_mul hq.ne_zero hpow_ne, hq.primeFactors, hpow_factors,
    Finset.sup_union, Finset.sup_singleton, hfactor_q, hfactor_b, pow_one] <;> rfl

/-- Express the conditional minimum as the quotient by the largest prime-power divisor. -/
theorem f_prime_mul_prime_pow_eq_div_Q_of_carry {b q a r : ℕ}
    (hb : b.Prime) (hq : q.Prime) (ha : 0 < a) (hne : b ≠ q) (hq_le : q ≤ b ^ r)
    (hcarry : ∀ k, 0 < k → k < q * b ^ a → q ∣ k → b ^ r ∣ (q * b ^ a).choose k) :
    _root_.Erdos700.f (q * b ^ a) = (q * b ^ a) / _root_.Erdos700.Q (q * b ^ a) := by
  rw [f_prime_mul_prime_pow_of_carry hb hq ha hne hq_le hcarry, Q_prime_mul_prime_pow hb hq ha hne]
  rcases le_total q (b ^ a) with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.mul_div_cancel _ (pow_pos hb.pos _)]
  · rw [min_eq_right h, max_eq_left h, Nat.mul_div_cancel_left _ hq.pos]

end LeftToSolve.Erdos700

namespace LeftToSolve.Erdos700

/-- Every power of a prime times a distinct prime of the form 11...1 in that
base attains the Erdős–Szekeres upper bound, for repunits of length at least two. -/
theorem repunit_prime_family (b r a : ℕ) (hb : b.Prime) (hr : 2 ≤ r)
    (hq : (repunit b r).Prime) (ha : 0 < a) :
    let q := repunit b r
    let n := q * b ^ a
    ¬ n.Prime ∧ 1 < n ∧ _root_.Erdos700.f n = min q (b ^ a) ∧
      _root_.Erdos700.f n = n / _root_.Erdos700.Q n := by
  dsimp only
  have hgt : b < repunit b r := by
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    rw [repunit_succ, repunit_succ]
    have := Nat.mul_le_mul_left b (by omega : 1 ≤ b * repunit b t + 1)
    omega
  have hle : repunit b r ≤ b ^ r := by
    have h := Nat.mul_le_mul_left (repunit b r) (by have := hb.one_lt; omega : 1 ≤ b - 1)
    rw [mul_one, repunit_mul_pred hb.one_lt] at h
    omega
  have hcarry := fun k (hk : 0 < k) (hlt : k < repunit b r * b ^ a) (hd : repunit b r ∣ k) =>
    pow_dvd_choose_repunit_index hb (by omega : 0 < r) hk hlt hd
  have hba : 1 < b ^ a := one_lt_pow₀ hb.one_lt ha.ne'
  have hn := Nat.mul_le_mul_left (repunit b r) hba.le
  rw [mul_one] at hn
  exact ⟨Nat.not_prime_mul hq.one_lt.ne' hba.ne', hq.one_lt.trans_le hn,
    f_prime_mul_prime_pow_of_carry hb hq ha hgt.ne hle hcarry,
    f_prime_mul_prime_pow_eq_div_Q_of_carry hb hq ha hgt.ne hle hcarry⟩

end LeftToSolve.Erdos700
