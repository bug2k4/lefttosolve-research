import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Covariance for an adaptive search for frozen squares. Each disjoint 2 × 2
block is a uniform letter with sixteen possible values. Letter zero denotes
the all-favored block, with either color chosen as the favored one.
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace BlockSearch

abbrev Letter := Fin 16
abbrev Input (ι : Type) := ι → Letter

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Exchange an independent uniform letter with one coordinate. -/
def swapAt (i : ι) : Equiv.Perm (Input ι × Letter) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨x, a⟩
    simp
  right_inv := by
    rintro ⟨x, a⟩
    simp

/-- Finite product summation with one coordinate resampled. -/
theorem resample (i : ι) (g : Input ι → Letter → ℝ) :
    (∑ x : Input ι, ∑ a : Letter, g (Function.update x i a) (x i)) =
    ∑ x : Input ι, ∑ a : Letter, g x a := by
  have h := Equiv.sum_comp (swapAt i) (fun p => g p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

def weight (a : Letter) : ℝ := if a = 0 then 15 else -1

/-- The factor h must not look at coordinate i. Multiplying by the
centered score for i has the same expectation as forcing i to zero and
taking the change in f, with the original factor h held fixed. -/
theorem coordinate_identity (i : ι) (f h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * f x * weight (x i)) =
    ∑ x : Input ι, h x * (f (Function.update x i 0) - f x) := by
  have step := resample i (fun x _ => if x i = 0 then h x * f x else 0)
  simp only [blind, Function.update_self, Finset.sum_ite_eq', Finset.mem_univ, if_true] at step
  have eq : (∑ x : Input ι, if x i = 0 then (16 : ℝ) * (h x * f x) else 0) =
      ∑ x : Input ι, h x * f (Function.update x i 0) := by
    rw [step]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x i = 0 <;> simp [hx]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold weight
  split <;> ring

theorem centered (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i)) = 0 := by
  simpa using coordinate_identity i (fun _ => 1) h blind

theorem variance (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i) ^ 2) = 15 * ∑ x, h x := by
  have local_eq (x : Input ι) :
      h x * weight (x i)^2 = 15 * h x + 14 * (h x * weight (x i)) := by
    unfold weight
    split <;> ring
  simp_rw [local_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, centered i h blind]
  ring

/-- A deterministic algorithm reading distinct blocks, with at most M queries.
The next address depends only on the values at addresses previously read.
A missing address is a blank time slot, allowing early stopping. -/
structure Search (ι : Type) (M : ℕ) where
  ask : Fin M → Input ι → Option ι
  fresh : ∀ {s t : Fin M} {x : Input ι} {i : ι}, s < t →
    ask s x = some i → ask t x = some i → False
  causal : ∀ (t : Fin M) (x y : Input ι),
    (∀ s : Fin M, s < t → ∀ i, ask s x = some i → y i = x i) →
    ask t y = ask t x

namespace Search

variable {M : ℕ} (q : Search ι M)

def hit (t : Fin M) (i : ι) (x : Input ι) : ℝ :=
  if q.ask t x = some i then 1 else 0

def inc (t : Fin M) (x : Input ι) : ℝ :=
  ∑ i : ι, q.hit t i x * weight (x i)

def score (x : Input ι) : ℝ := ∑ t, q.inc t x

omit [Fintype ι] in
/-- All addresses through the query of i are insensitive to the letter at i. -/
theorem stable {t : Fin M} {x : Input ι} {i : ι}
    (ht : q.ask t x = some i) (a : Letter) {s : Fin M} (hs : s ≤ t) :
    q.ask s (Function.update x i a) = q.ask s x := by
  apply q.causal
  intro u hu j hj
  have hn : j ≠ i := by
    rintro rfl
    exact q.fresh (lt_of_lt_of_le hu hs) hj ht
  exact Function.update_of_ne hn _ _

omit [Fintype ι] in
theorem hit_blind (t : Fin M) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) = q.hit t i x := by
  by_cases ht : q.ask t x = some i
  · simp [hit, q.stable ht a le_rfl]
  · have hn : q.ask t (Function.update x i a) ≠ some i := by
      intro h
      have hh := q.stable h (x i) le_rfl
      apply ht
      simpa using hh.trans h
    simp [hit, hn, ht]

theorem past_blind {s t : Fin M} (hst : s < t) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) * q.inc s (Function.update x i a) =
      q.hit t i x * q.inc s x := by
  rw [q.hit_blind]
  by_cases ht : q.ask t x = some i
  · congr 1
    unfold inc
    apply Finset.sum_congr rfl
    intro j _
    unfold hit
    rw [q.stable ht a hst.le]
    by_cases hj : q.ask s x = some j
    · have hne : j ≠ i := by
        rintro rfl
        exact q.fresh hst hj ht
      rw [Function.update_of_ne hne]
    · simp [hj]
  · simp [hit, ht]

/-- Earlier scores are orthogonal to the next centered score. -/
theorem orthogonal_lt {s t : Fin M} (hst : s < t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  calc
    _ = ∑ x : Input ι, ∑ i : ι, (q.hit t i x * q.inc s x) * weight (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      exact centered i (fun x => q.hit t i x * q.inc s x) (q.past_blind hst i)

theorem orthogonal {s t : Fin M} (hst : s ≠ t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact q.orthogonal_lt h
  · simp_rw [mul_comm (q.inc s _)]
    exact q.orthogonal_lt h

lemma hit_bound (t : Fin M) (x : Input ι) : (∑ i, q.hit t i x) ≤ 1 := by
  cases h : q.ask t x with
  | none => simp [hit, h]
  | some i => simp [hit, h]

lemma inc_sq (t : Fin M) (x : Input ι) :
    (q.inc t x)^2 = ∑ i, q.hit t i x * weight (x i)^2 := by
  cases h : q.ask t x with
  | none => simp [inc, hit, h]
  | some i => simp [inc, hit, h, ite_mul]

theorem one_slot (t : Fin M) :
    (∑ x : Input ι, (q.inc t x)^2) ≤ 15 * (Fintype.card (Input ι) : ℝ) := by
  simp_rw [q.inc_sq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, (15 : ℝ) * ∑ x, q.hit t i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact variance i (q.hit t i) (q.hit_blind t i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => q.hit_bound t x)

/-- A finite-sum version of the stopped score second-moment bound. -/
theorem score_bound :
    (∑ x : Input ι, q.score x ^ 2) ≤ 15 * M * (Fintype.card (Input ι) : ℝ) := by
  calc
    _ = ∑ s : Fin M, ∑ t : Fin M, ∑ x : Input ι, q.inc s x * q.inc t x := by
      simp_rw [score, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ s : Fin M, ∑ x : Input ι, (q.inc s x)^2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single s]
      · simp_rw [sq]
      · intro t _ h
        exact q.orthogonal (Ne.symm h)
      · simp
    _ ≤ ∑ _s : Fin M, 15 * (Fintype.card (Input ι) : ℝ) :=
      Finset.sum_le_sum (fun s _ => q.one_slot s)
    _ = _ := by simp; ring

#print axioms score_bound

def increase (f : Input ι → Bool) : Prop :=
  ∀ (x : Input ι) (i : ι), f x = true → f (Function.update x i 0) = true

def event (f : Input ι → Bool) (x : Input ι) : ℝ := if f x then 1 else 0

def raises (f : Input ι → Bool) (t : Fin M) (x : Input ι) : Bool :=
  match q.ask t x with
  | none => false
  | some i => !f x && f (Function.update x i 0)

/-- Each query address occurs at most once, so counting pivotal slots
counts the distinct queried blocks whose promotion would force f. -/
def pivots (f : Input ι → Bool) (x : Input ι) : Finset (Fin M) :=
  Finset.univ.filter fun t => q.raises f t x = true

variable {f : Input ι → Bool}

lemma pivot_eq (hf : increase f) (t : Fin M) (x : Input ι) :
    (if q.raises f t x then (1 : ℝ) else 0) =
    ∑ i, q.hit t i x * (event f (Function.update x i 0) - event f x) := by
  cases h : q.ask t x with
  | none => simp [raises, hit, h]
  | some i =>
    rw [Finset.sum_eq_single i]
    · cases hx : f x with
      | true => simp [raises, hit, h, hx, event, hf x i hx]
      | false => simp [raises, hit, h, hx, event]
    · intro j _ hj
      simp [hit, h, Ne.symm hj]
    · simp

lemma slot_covariance (hf : increase f) (t : Fin M) :
    (∑ x : Input ι, if q.raises f t x then (1 : ℝ) else 0) =
    ∑ x : Input ι, event f x * q.inc t x := by
  simp_rw [q.pivot_eq hf]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ x : Input ι, q.hit t i x * event f x * weight (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (coordinate_identity i (event f) (q.hit t i) (q.hit_blind t i)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem pivot_covariance (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
    ∑ x : Input ι, event f x * q.score x := by
  unfold pivots score
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x t => event f x * q.inc t x)]
  exact Finset.sum_congr rfl (fun t _ => q.slot_covariance hf t)

/-- The square of the expected number of queried upward pivotals is
at most 15 M under the uniform product law. Here 15 = (1-p)/p for p=1/16.
No assumption that the algorithm determines f is needed. -/
theorem pivotal_bound (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  rw [q.pivot_covariance hf]
  have he : (∑ x : Input ι, event f x ^ 2) ≤ (Fintype.card (Input ι) : ℝ) := by
    have hu (x : Input ι) : event f x ^ 2 ≤ 1 := by
      unfold event
      split <;> norm_num
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hu x)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (event f) q.score).trans ?_
  refine (mul_le_mul he q.score_bound (by positivity) (by positivity)).trans_eq ?_
  ring

#print axioms pivotal_bound

/-- The expected score vanishes also for an adaptive algorithm. -/
theorem score_zero : (∑ x : Input ι, q.score x) = 0 := by
  simp_rw [score, inc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact centered i (q.hit t i) (q.hit_blind t i)

/-- The signed indicator 2 f - 1 has square one. Centering in this way
gives a factor of four in the squared estimate for Boolean events. -/
theorem signed_pivotal_bound (hf : increase f) :
    (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have he (x : Input ι) : (2 * event f x - 1)^2 = 1 := by
    unfold event
    split <;> norm_num
  have eq : (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
      ∑ x : Input ι, (2 * event f x - 1) * q.score x := by
    rw [q.pivot_covariance hf]
    simp_rw [sub_mul, one_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, q.score_zero, sub_zero, Finset.mul_sum]
  rw [eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => 2 * event f x - 1) q.score).trans ?_
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left q.score_bound (by positivity)).trans_eq ?_
  ring

/-- If every input in A has at least k queried upward pivotals, then
4 k² P(A)² ≤ 15 M. No measurability of A at the stopping time is needed. -/
theorem stage_bound (hf : increase f) (A : Finset (Input ι)) (k : ℕ)
    (many : ∀ x ∈ A, k ≤ (q.pivots f x).card) :
    (2 * k * (A.card : ℝ))^2 ≤ 15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have hsum : (∑ _x ∈ A, (k : ℝ)) ≤ ∑ x : Input ι, ((q.pivots f x).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ A, ((q.pivots f x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact_mod_cast many x hx
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine le_trans ?_ (q.signed_pivotal_bound hf)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc, mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

#print axioms stage_bound

/-- A deterministic exposure partitions the surviving inputs P by their
known prefix. Each surviving prefix has a full independent suffix of
fresh letters. A is the event of also passing the current stage.
The algorithm and increasing target may depend on the prefix.
Neither the algorithm nor its stopped transcript has to decide A. -/
def ExposedStage {Ω : Type} (P A : Finset Ω) (M k : ℕ) : Prop :=
  A ⊆ P ∧ ∃ (s r : ℕ) (e : (Fin s × Input (Fin r)) ≃ ↥P)
      (alg : Fin s → Search (Fin r) M) (f : Fin s → Input (Fin r) → Bool),
    (∀ j, increase (f j)) ∧ ∀ j x, (e (j,x)).val ∈ A →
      k ≤ ((alg j).pivots (f j) x).card

/-- Average the pivotal estimate over the possible pasts. -/
theorem conditional_stage {Ω : Type} [DecidableEq Ω] {P A : Finset Ω} {k : ℕ}
    (h : ExposedStage P A M k) (hk : 0 < k)
    {δ : ℝ} (hd : 0 ≤ δ) (budget : 15 * (M : ℝ) ≤ (2 * k * δ)^2) :
    (A.card : ℝ) ≤ δ * P.card := by
  obtain ⟨sub, s, r, e, alg, g, hg, many⟩ := h
  let E (j : Fin s) : Finset (Input (Fin r)) :=
    Finset.univ.filter fun x => (e (j,x)).val ∈ A
  have bound (j : Fin s) :
      ((E j).card : ℝ) ≤ δ * Fintype.card (Input (Fin r)) := by
    have hsq := (alg j).stage_bound (hg j) (E j) k
      (fun x hx => many j x (Finset.mem_filter.mp hx).2)
    have hmul := mul_le_mul_of_nonneg_right budget
      (sq_nonneg (Fintype.card (Input (Fin r)) : ℝ))
    have hu := hsq.trans hmul
    rw [← mul_pow, mul_assoc (2 * (k : ℝ)) δ] at hu
    exact le_of_mul_le_mul_left ((sq_le_sq₀ (by positivity) (by positivity)).mp hu)
      (by positivity)
  have sizeA : (A.card : ℝ) = ∑ j : Fin s, ((E j).card : ℝ) := by
    let a (x : Ω) : ℝ := if x ∈ A then 1 else 0
    have hp : (∑ x : ↥P, a x.val) = (A.card : ℝ) := by
      change (∑ x ∈ P.attach, a x.val) = _
      rw [Finset.sum_attach]
      unfold a
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
    rw [← hp, ← Equiv.sum_comp e (fun x => a x.val), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    unfold a E
    rw [Finset.sum_boole]
  have sizeP : P.card = s * Fintype.card (Input (Fin r)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      (Fintype.card_congr e).symm
  rw [sizeA, sizeP]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  ring

/-- Iterate over nested events in the original sample space. The
number of exposed and fresh coordinates may change at every stage.
There is no independence hypothesis relating the stage events. -/
theorem iterate_stages {Ω : Type} [DecidableEq Ω] (P : ℕ → Finset Ω)
    (B : ℕ) {k : ℕ} (hk : 0 < k) {δ : ℝ} (hd : 0 ≤ δ)
    (budget : 15 * (M : ℝ) ≤ (2 * k * δ)^2)
    (steps : ∀ j < B, ExposedStage (P j) (P (j+1)) M k) :
    ((P B).card : ℝ) ≤ δ^B * (P 0).card := by
  induction B with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    refine (conditional_stage (steps n n.lt_succ_self) hk hd budget).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left prev hd

#print axioms conditional_stage
#print axioms iterate_stages

end Search

#print axioms Search.past_blind

#print axioms resample
#print axioms coordinate_identity
#print axioms centered
#print axioms variance

end BlockSearch
