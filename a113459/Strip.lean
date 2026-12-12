import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Squarefree progressions with constant prime signature.
Adapted from the signature definition in statements/oeis-a113459.lean by
@poyih at lefttosolve2/open-math-agents, blob 9ba24de37419e30e1c980b4683d0a39561b81ccf.
Left to Solve (https://lefttosolve.com). Copyright 2026 Guillaume Baud
and the Left to Solve contributors. Apache-2.0. Source https://oeis.org/A113459.
New standalone results for bug2k4 by OpenAI Codex with GPT-6.3 Astra.
The square-divisibility obstruction goes back to @thejaytang, note 609220.
-/

namespace OMA.S_oeis_a113459

/-- The prime signature of `m`: the multiset of the exponents in its prime factorization. -/
noncomputable def signature (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map (fun p => m.factorization p)

end OMA.S_oeis_a113459

namespace SquarefreeProgression
open OMA.S_oeis_a113459

def Run (n s d : ℕ) : Prop := 0 < d ∧ ∀ i < n, signature (s + i*d) = signature s

variable {s d n p q g m y : ℕ}

theorem sig_ones (hs : Squarefree s) :
    signature s = Multiset.replicate s.primeFactors.card 1 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨by simp [signature], ?_⟩
  intro b hb
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hb
  have hv := Nat.mem_primeFactors.mp (Finset.mem_val.mp hp)
  exact Nat.factorization_eq_one_of_squarefree hs hv.1 hv.2.1

theorem same_iff (hs : Squarefree s) (hy : y ≠ 0) :
    signature y = signature s ↔
      Squarefree y ∧ y.primeFactors.card = s.primeFactors.card := by
  constructor
  · intro he
    have hc := congrArg Multiset.card he
    simp [signature] at hc
    refine ⟨Nat.squarefree_of_factorization_le_one hy ?_, hc⟩
    intro p
    by_cases hp : Nat.Prime p
    · by_cases h : p ∣ y
      · have hm : y.factorization p ∈ signature y :=
          Multiset.mem_map.mpr ⟨p, Finset.mem_val.mpr (Nat.mem_primeFactors.mpr ⟨hp,h,hy⟩), rfl⟩
        rw [he, sig_ones hs] at hm
        exact le_of_eq (Multiset.mem_replicate.mp hm).2
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega
  · rintro ⟨hsq, hc⟩
    rw [sig_ones hsq, sig_ones hs, hc]

theorem Run.sq (hr : Run n s d) (hs : Squarefree s) {i : ℕ} (hi : i < n) :
    Squarefree (s + i*d) :=
  ((same_iff hs (Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hs.ne_zero) _))).mp
    (hr.2 i hi)).1

theorem hit (s d m : ℕ) (hm : 0 < m) (hc : Nat.Coprime d m) :
    ∃ i < m, m ∣ s + i*d := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let z : ZMod m := -(s : ZMod m) * (d : ZMod m)⁻¹
  refine ⟨z.val, z.val_lt, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc, mul_comm _ (d : ZMod m), ZMod.coe_mul_inv_eq_one _ hc, mul_one, add_neg_cancel]

theorem Run.small (hr : Run n s d) (hs : Squarefree s)
    (hp : Nat.Prime p) (hpn : p*p ≤ n) : p ∣ d := by
  by_contra h
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right 2
  rw [pow_two] at hc
  obtain ⟨i,hi,hd⟩ := hit s d (p*p) (Nat.mul_pos hp.pos hp.pos) hc
  exact Nat.squarefree_iff_prime_squarefree.mp (hr.sq hs (hi.trans_le hpn)) p hp hd

theorem Run.sharp (hr : Run n s d) (hs : Squarefree s) (hp : Nat.Prime p)
    (hps : p ∣ s) (hpn : p*(p-1) < n) : p ∣ d := by
  by_contra h
  obtain ⟨u,hu⟩ := hps
  obtain ⟨k,hk,hdiv⟩ := hit u d p hp.pos (hp.coprime_iff_not_dvd.mpr h).symm
  have hi := lt_of_le_of_lt (Nat.mul_le_mul_left p (show k ≤ p-1 by omega)) hpn
  apply Nat.squarefree_iff_prime_squarefree.mp (hr.sq hs hi) p hp
  rw [hu, Nat.mul_assoc, ← Nat.mul_add]
  exact Nat.mul_dvd_mul_left _ hdiv

theorem sf_dvd (hg : Squarefree g) (hd : d ≠ 0)
    (ha : ∀ p : ℕ, Nat.Prime p → p ∣ g → p ∣ d) : g ∣ d := by
  apply (Nat.prod_primeFactors_of_squarefree hg) ▸
    (Nat.prod_primeFactors_dvd_iff hd (n := g)).mpr ?_
  intro p hp
  obtain ⟨hp',hpg,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp',ha p hp' hpg,hd⟩

theorem count_mul (hs : Squarefree (g*m)) :
    (g*m).primeFactors.card = g.primeFactors.card + m.primeFactors.card := by
  have hc := Nat.coprime_of_squarefree_mul hs
  obtain ⟨hg,hm⟩ := (Nat.squarefree_mul hc).mp hs
  rw [Nat.primeFactors_mul hg.ne_zero hm.ne_zero]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hp hq
  have h := Nat.mem_primeFactors.mp hp
  exact h.1.not_dvd_one (hc ▸ Nat.dvd_gcd h.2.1 (Nat.mem_primeFactors.mp hq).2.1 : p ∣ 1)

#print axioms SquarefreeProgression.Run.sharp
theorem scaleClean (hs : Squarefree (g*m))
    (clean : Run n m d → ∀ i < n, g.Coprime (m+i*d)) :
    Run n (g*m) (g*d) ↔ Run n m d := by
  have hc := Nat.coprime_of_squarefree_mul hs
  obtain ⟨hg,hm⟩ := (Nat.squarefree_mul hc).mp hs
  have hgp := Nat.pos_of_ne_zero hg.ne_zero
  have hmp := Nat.pos_of_ne_zero hm.ne_zero
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero (fun e => by have := h.1; simp [e] at this), ?_⟩
    intro i hi
    have hh := h.2 i hi
    rw [show g*m+i*(g*d) = g*(m+i*d) by ring] at hh
    have hy := Nat.add_pos_left hmp (i*d)
    obtain ⟨sq, card⟩ := (same_iff hs (Nat.mul_pos hgp hy).ne').mp hh
    rw [count_mul sq, count_mul hs] at card
    exact (same_iff hm hy.ne').mpr
      ⟨(Nat.squarefree_mul (Nat.coprime_of_squarefree_mul sq)).mp sq |>.2,
        Nat.add_left_cancel card⟩
  · intro h
    refine ⟨Nat.mul_pos hgp h.1, ?_⟩
    intro i hi
    have hy := Nat.add_pos_left hmp (i*d)
    obtain ⟨sq, card⟩ := (same_iff hm hy.ne').mp (h.2 i hi)
    have cop := clean h i hi
    have full := (Nat.squarefree_mul cop).mpr ⟨hg, sq⟩
    rw [show g*m+i*(g*d) = g*(m+i*d) by ring]
    apply (same_iff hs full.ne_zero).mpr
    exact ⟨full, by rw [count_mul full, count_mul hs, card]⟩

/-- Multiplication by g preserves this complete progression, provided its
prime divisors have squares at most n. No assumptions on d are needed. -/
theorem scale (hs : Squarefree (g*m))
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ∣ g → p*p ≤ n) :
    Run n (g*m) (g*d) ↔ Run n m d := by
  apply scaleClean hs
  intro h i hi
  have hc := Nat.coprime_of_squarefree_mul hs
  have hm := ((Nat.squarefree_mul hc).mp hs).2
  apply Nat.coprime_of_dvd
  intro p hp hpg hdiv
  have hpd := h.small hm hp (hsmall p hp hpg)
  have hpm := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).mp hdiv
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpg hpm : p ∣ 1)

/-- All valid differences are recovered, including their common divisor. -/
theorem strip (hs : Squarefree (g*m))
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ∣ g → p*p ≤ n) :
    Run n (g*m) d ↔ ∃ e : ℕ, d = g*e ∧ Run n m e := by
  constructor
  · intro hr
    have hg := ((Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hs)).mp hs).1
    obtain ⟨e,he⟩ := sf_dvd hg hr.1.ne' (fun p hp hpg => hr.small hs hp (hsmall p hp hpg))
    exact ⟨e,he,(scale hs hsmall).mp (he ▸ hr)⟩
  · rintro ⟨e,rfl,h⟩
    exact (scale hs hsmall).mpr h

/-- A later positive multiple of a squarefree start must change signature. -/
theorem Run.noMultiple (hr : Run n s d) (hs : Squarefree s)
    {i : ℕ} (hi : 0 < i) (hin : i < n) (hd : s ∣ i*d) : False := by
  have hyp := Nat.add_pos_left (Nat.pos_of_ne_zero hs.ne_zero) (i*d)
  obtain ⟨hy, hc⟩ := (same_iff hs hyp.ne').mp (hr.2 i hin)
  have he : s.primeFactors = (s + i*d).primeFactors :=
    Finset.eq_of_subset_of_card_le
      (Nat.primeFactors_mono (dvd_add (dvd_refl s) hd) hyp.ne') hc.le
  have eq := congrArg (fun a : Finset ℕ => ∏ p ∈ a, p) he
  rw [Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_of_squarefree hy] at eq
  have := Nat.mul_pos hi hr.1
  omega

/-- q may be the largest prime divisor and p the second largest, or 1
if s is prime. Only the displayed cover condition is needed. -/
theorem topBound (hr : Run n s d) (hs : Squarefree s) (hq : 0 < q)
    (cover : ∀ x : ℕ, Nat.Prime x → x ∣ s → x = q ∨ x ≤ p) :
    n ≤ max q (p*(p-1)) := by
  by_contra h
  have hq' : q < n := by omega
  apply hr.noMultiple hs hq hq'
  apply sf_dvd hs (Nat.mul_pos hq hr.1).ne'
  intro x hx hxs
  rcases cover x hx hxs with rfl | hxp
  · exact dvd_mul_right _ _
  · have le := Nat.mul_le_mul hxp (Nat.sub_le_sub_right hxp 1)
    exact dvd_mul_of_dvd_right (hr.sharp hs hx hxs (by omega)) q

#print axioms SquarefreeProgression.strip
#print axioms SquarefreeProgression.topBound
/-- With g equal to gcd(s,d), the complementary start m bounds the
length, and so does p(p-1) for every prime p dividing m. -/
theorem gcdBound (hr : Run n (g*m) d) (hs : Squarefree (g*m))
    (hgd : Nat.gcd (g*m) d = g) :
    n ≤ m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → n ≤ p*(p-1) := by
  have cop := Nat.coprime_of_squarefree_mul hs
  obtain ⟨_, hm⟩ := (Nat.squarefree_mul cop).mp hs
  constructor
  · by_contra h
    apply hr.noMultiple hs (Nat.pos_of_ne_zero hm.ne_zero) (by omega)
    have hgd' : g ∣ d := hgd ▸ Nat.gcd_dvd_right (g*m) d
    rw [Nat.mul_comm m d]
    exact Nat.mul_dvd_mul_right hgd' m
  · intro p hp hpm
    by_contra h
    have hps := dvd_mul_of_dvd_right hpm g
    have hpd := hr.sharp hs hp hps (by omega)
    have hpg : p ∣ g := hgd ▸ Nat.dvd_gcd hps hpd
    exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd hpg hpm : p ∣ 1)

#print axioms SquarefreeProgression.gcdBound
theorem pairSig (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    signature (p*q) = Multiset.replicate 2 1 := by
  have cop := hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hs := (Nat.squarefree_mul cop).mpr ⟨hp.squarefree,hq.squarefree⟩
  rw [sig_ones hs, count_mul hs, hp.primeFactors, hq.primeFactors]
  rfl

/-- At length 3, a common factor of 2 need not preserve a valid run. -/
theorem shortExample : Run 3 15 31 ∧ ¬ Run 3 (2*15) (2*31) := by
  have f : signature 15 = Multiset.replicate 2 1 :=
    pairSig (p := 3) (q := 5) (by decide) (by decide) (by decide)
  have f1 : signature 46 = Multiset.replicate 2 1 :=
    pairSig (p := 2) (q := 23) (by decide) (by decide) (by decide)
  have f2 : signature 77 = Multiset.replicate 2 1 :=
    pairSig (p := 7) (q := 11) (by decide) (by decide) (by decide)
  constructor
  · refine ⟨by decide, ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact f1.trans f.symm
    · exact f2.trans f.symm
  · intro h
    have hs15 : Squarefree (3*5 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
    have hs : Squarefree (2*15 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 15)).mpr
      ⟨Nat.prime_two.squarefree,hs15⟩
    exact Nat.squarefree_iff_prime_squarefree.mp (h.sq hs (i := 1) (by decide))
      2 Nat.prime_two (by decide)

#print axioms SquarefreeProgression.shortExample
theorem primeRun (hq : q.Prime) (hd : 0 < d) :
    Run n q d ↔ ∀ i < n, Nat.Prime (q+i*d) := by
  constructor
  · intro h i hi
    have hy := Nat.add_pos_left hq.pos (i*d)
    obtain ⟨sf, card⟩ := (same_iff hq.squarefree hy.ne').mp (h.2 i hi)
    rw [hq.primeFactors, Finset.card_singleton] at card
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp card
    have hprime := (Nat.mem_primeFactors.mp (show r ∈ (q+i*d).primeFactors from
      hr.symm ▸ Finset.mem_singleton_self r)).1
    have he := Nat.prod_primeFactors_of_squarefree sf
    rw [hr, Finset.prod_singleton] at he
    exact he ▸ hprime
  · intro h
    refine ⟨hd, ?_⟩
    intro i hi
    rw [sig_ones (h i hi).squarefree, sig_ones hq.squarefree,
      (h i hi).primeFactors, hq.primeFactors, Finset.card_singleton, Finset.card_singleton]

/-- At every length strictly greater than p(p−1) the remaining factor q
must itself trace a prime progression, and all such progressions lift. -/
theorem longRun (hs : Squarefree (g*q)) (hq : q.Prime) (hpq : p < q)
    (cover : ∀ x : ℕ, Nat.Prime x → x ∣ g → x ≤ p) (hn : p*(p-1) < n) :
    Run n (g*q) d ↔
      ∃ e : ℕ, d = g*e ∧ 0 < e ∧ ∀ i < n, Nat.Prime (q+i*e) := by
  have clean (e : ℕ) (h : Run n q e) (i : ℕ) (hi : i < n) :
      g.Coprime (q+i*e) := by
    have ht := (primeRun hq h.1).mp h i hi
    apply Nat.coprime_of_dvd
    intro x hx hxg hd
    have eq := (Nat.prime_dvd_prime_iff_eq hx ht).mp hd
    have := cover x hx hxg
    omega
  constructor
  · intro hr
    have hg := ((Nat.squarefree_mul (Nat.coprime_of_squarefree_mul hs)).mp hs).1
    have hd : g ∣ d := by
      apply sf_dvd hg hr.1.ne'
      intro x hx hxg
      have le := cover x hx hxg
      exact hr.sharp hs hx (dvd_mul_of_dvd_left hxg q)
        (lt_of_le_of_lt (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)) hn)
    obtain ⟨e,he⟩ := hd
    have small := (scaleClean hs (clean e)).mp (he ▸ hr)
    exact ⟨e, he, small.1, (primeRun hq small.1).mp small⟩
  · rintro ⟨e,rfl,he,ht⟩
    exact (scaleClean hs (clean e)).mpr ((primeRun hq he).mpr ht)

/-- At the competing endpoint the two largest primes suffice. -/
theorem pairRun (hs : Squarefree (g*(p*q)))
    (cover : ∀ x : ℕ, Nat.Prime x → x ∣ g → x < p) :
    Run (p*(p-1)) (g*(p*q)) d ↔ ∃ e : ℕ, d = g*e ∧ Run (p*(p-1)) (p*q) e := by
  apply strip hs
  intro x hx hxg
  have lt := cover x hx hxg
  exact Nat.mul_le_mul lt.le (by omega)

#print axioms SquarefreeProgression.longRun
#print axioms SquarefreeProgression.pairRun

private theorem six_cover (x : ℕ) (hx : x.Prime) (hd : x ∣ 6) : x ≤ 3 := by
  rcases hx.dvd_mul.mp (show x ∣ 2*3 from hd) with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · exact Nat.le_of_dvd (by decide) h

private theorem sf_six_mul (hq : q.Prime) (hl : 3 < q) : Squarefree (6*q) := by
  have cop : Nat.Coprime 6 q := by
    apply Nat.coprime_of_dvd
    intro x hx h6 hd
    have := six_cover x hx h6
    have := (Nat.prime_dvd_prime_iff_eq hx hq).mp hd
    omega
  have hs6 : Squarefree (2*3 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 3).squarefree⟩
  exact (Nat.squarefree_mul cop).mpr ⟨hs6,hq.squarefree⟩

private theorem bound_six_mul (hq : q.Prime) (hl : 3 < q) (hr : Run n (6*q) d) :
    n ≤ max q 6 := by
  apply topBound (p := 3) hr (sf_six_mul hq hl) hq.pos
  intro x hx h
  rcases hx.dvd_mul.mp h with h | h
  · exact Or.inr (six_cover x hx h)
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hq).mp h)

-- The two alternatives in the bound both occur, without conjectures.
set_option maxRecDepth 4096 in
theorem max30 : Run 6 30 376 ∧ ∀ n d, Run n 30 d → n ≤ 6 := by
  refine ⟨?_, fun _ _ h => bound_six_mul (q := 5) (by decide) (by decide) h⟩
  have sf : Squarefree (2*(3*5) : ℕ) := sf_six_mul (q := 5) (by decide) (by decide)
  apply (pairRun sf (fun x _ hx => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hx
    omega)).mpr
  refine ⟨188, rfl, by decide, ?_⟩
  intro i hi
  have h : signature 15 = Multiset.replicate 2 1 :=
    pairSig (p := 3) (q := 5) (by decide) (by decide) (by decide)
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (pairSig (p := 7) (q := 29) (by decide) (by decide) (by decide)).trans h.symm
  · exact (pairSig (p := 17) (q := 23) (by decide) (by decide) (by decide)).trans h.symm
  · exact (pairSig (p := 3) (q := 193) (by decide) (by decide) (by decide)).trans h.symm
  · exact (pairSig (p := 13) (q := 59) (by decide) (by decide) (by decide)).trans h.symm
  · exact (pairSig (p := 5) (q := 191) (by decide) (by decide) (by decide)).trans h.symm

set_option maxRecDepth 4096 in
theorem max42 : Run 7 42 900 ∧ ∀ n d, Run n 42 d → n ≤ 7 := by
  refine ⟨?_, fun _ _ h => bound_six_mul (q := 7) (by decide) (by decide) h⟩
  have sf := sf_six_mul (q := 7) (by decide) (by decide)
  apply (longRun (n := 7) (d := 900) sf (by decide) (by decide : 3 < 7)
    six_cover (by decide)).mpr
  refine ⟨150, rfl, by decide, ?_⟩
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms SquarefreeProgression.max30
#print axioms SquarefreeProgression.max42

end SquarefreeProgression
