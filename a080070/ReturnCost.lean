import Std

/-!
Quantitative return inequality for A080070, using the exact tree definitions
from statements/oeis-a080070.lean, blob 1096d206519820a5b54bcd50c69b1fcdd80acdf4
in lefttosolve2/open-math-agents (Apache-2.0). See https://oeis.org/A080070.
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modified for standalone checking with Std, including the new ReturnCost
namespace in place of the open conjecture.
The flag invariant is due to the project contributors, notably anywheredoor
(notes 842865–842874). This proof works in the reflected forest, where
the inverse transform admits direct structural induction. The return
criterion is due to Qianfanshuihe (2456825), building on JohnnyHBomb (2403022).
OpenAI Codex with GPT-6.3 Astra for bug2k4.
-/

namespace OMA.S_oeis_a080070

local notation "ℕ" => Nat

/-- Binary trees. -/
inductive BT
  | leaf : BT
  | node : BT → BT → BT

namespace BT

/-- The Dyck word (parenthesization) of a binary tree; `true` is `1`, `false` is `0`. -/
def word : BT → List Bool
  | leaf => []
  | node l r => true :: word l ++ false :: word r

/-- Reflection of the binary tree (A057163). -/
def mirror : BT → BT
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)

/-- Concatenation of the forests encoded by two binary trees. -/
def fappend : BT → BT → BT
  | leaf, b => b
  | node l r, b => node l (fappend r b)

/-- Reflection as a general tree / forest (A057164). -/
def refl : BT → BT
  | leaf => leaf
  | node l r => fappend (refl r) (node (refl l) leaf)

end BT

/-- The terms of A080068 / A080070 as binary trees: start from the empty tree; each step reflects
as a general tree, plants a new root stem, and reflects the binary tree. -/
def seqT : ℕ → BT
  | 0 => BT.leaf
  | n + 1 => BT.mirror (BT.node (BT.refl (seqT n)) BT.leaf)

end OMA.S_oeis_a080070

namespace ReturnCost
open OMA.S_oeis_a080070 BT

def sz : BT → Nat
  | leaf => 0
  | node l r => sz l + sz r + 1

def roots : BT → Nat
  | leaf => 0
  | node _ r => roots r + 1

def kid : BT → BT
  | leaf => leaf
  | node l _ => l

def nz : BT → Bool
  | leaf => false
  | node _ _ => true

def put (l r : BT) := fappend l (node r leaf)
def H (x : BT) := BT.refl (mirror x)

theorem H_node (l r : BT) : H (node l r) = put (H l) (H r) := rfl

@[simp] theorem sz_put (l r : BT) : sz (put l r) = sz l + sz r + 1 := by
  induction l with
  | leaf => simp [put, fappend, sz]
  | node a b _ ih =>
    change sz a + sz (put b r) + 1 = _
    rw [ih, sz]
    omega

@[simp] theorem nz_put (l r : BT) : nz (put l r) = true := by cases l <;> rfl
@[simp] theorem roots_put (l r : BT) : roots (put l r) = roots l + 1 := by
  induction l with
  | leaf => rfl
  | node a b _ ih => exact congrArg Nat.succ ih

@[simp] theorem nz_H (l : BT) : nz (H l) = nz l := by
  cases l with
  | leaf => rfl
  | node a b => exact nz_put _ _

@[simp] theorem sz_H (l : BT) : sz (H l) = sz l := by
  induction l with
  | leaf => rfl
  | node a b ha hb => rw [H_node, sz_put, ha, hb, sz]

theorem kid_put (l r : BT) (h : nz l = true) : kid (put l r) = kid l := by
  cases l with
  | leaf => cases h
  | node a b => rfl

def legal (p c q : Bool) : Bool := if c then p || q else !(p && q)
def ok (p q : Bool) : BT → Bool
  | leaf => true
  | node l r => legal p (nz l) (nz r || q) && ok false false l && ok true q r

theorem ok_put (p q : Bool) (l r : BT) :
    ok p q (put l r) =
    (ok p true l && legal (p || nz l) (nz r) q && ok false false r) := by
  induction l generalizing p with
  | leaf => simp [put, fappend, ok, nz]
  | node a b _ ih =>
    change ok p q (node a (put b r)) = _
    simp only [ok, nz_put, ih, nz.eq_2, Bool.or_true, Bool.true_or, Bool.and_assoc]

theorem ok_H (t : BT) (q : Bool) : ok false q (H t) = ok (!q) false t := by
  induction t generalizing q with
  | leaf => rfl
  | node l r hl hr =>
    have rot (a b : Bool) : legal a b q = legal (!q) a b := by
      cases a <;> cases b <;> cases q <;> rfl
    simp only [H_node, ok_put, hl, hr, nz_H, Bool.false_or, rot (nz l) (nz r),
      Bool.not_true, Bool.not_false, ok, Bool.or_false]
    rw [Bool.and_comm (ok false false l)]

def Z (n : Nat) := BT.refl (seqT n)
theorem advance (n : Nat) : Z (n+1) = put (H (Z n)) leaf := rfl

theorem Z_ok (n : Nat) : ok false false (Z n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advance, ok_put, ok_H, ih, nz, legal, ok]

theorem Z_sz (n : Nat) : sz (Z n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance, sz_put, sz_H, ih]; rfl

/-- Each extra root in H t costs at least two vertices of t. -/
theorem toll (t : BT) (hv : ok false false t = true) (hp : nz t = true) :
    sz (kid (H t)) + 1 + 2 * (roots (H t) - 1) ≤ sz t := by
  induction t with
  | leaf => cases hp
  | node l r hl _ =>
    rw [H_node, roots_put, sz]
    cases l with
    | leaf => change sz (H r) + 1 + 2 * (0 + 1 - 1) ≤ 0 + sz r + 1
              rw [sz_H]; omega
    | node a b =>
      have hr : 1 ≤ sz r := by
        cases r with
        | leaf => simp [ok, legal, nz] at hv
        | node c d => rw [sz]; omega
      have good : ok false false (node a b) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
      have h := hl good rfl
      rw [kid_put _ _ (by rw [nz_H]; rfl)]
      omega

#print axioms ReturnCost.toll

def U (n : Nat) := kid (Z n)
def d (n : Nat) := roots (Z (n+1))
def visit (n : Nat) : Prop := U n = leaf

theorem form {n : Nat} (hn : 0 < n) : ∃ r, Z n = node (U n) r := by
  unfold U
  have h := Z_sz n
  cases he : Z n with
  | leaf => rw [he, sz] at h; omega
  | node l r => exact ⟨r,rfl⟩

theorem arity {n : Nat} (hn : 0 < n) : d n = roots (H (U n)) + 2 := by
  obtain ⟨r, hr⟩ := form hn
  unfold d
  rw [advance, hr, H_node, roots_put, roots_put]

theorem initial {n : Nat} (hn : 0 < n) (hv : visit n) : sz (U (n+1)) + 1 = n := by
  obtain ⟨r, hr⟩ := form hn
  have h := Z_sz n
  unfold visit at hv
  rw [hr, hv, sz] at h
  unfold U
  rw [advance, hr, hv, H_node]
  change sz (H r) + 1 = n
  rw [sz_H]
  simp [sz] at h
  exact h

theorem charge {n : Nat} (hn : 0 < n) (hv : ¬visit n) :
    sz (U (n+1)) + 1 + 2 * (d n - 3) ≤ sz (U n) := by
  obtain ⟨r, hr⟩ := form hn
  have hp : nz (U n) = true := by
    unfold visit at hv
    cases he : U n with
    | leaf => exact False.elim (hv he)
    | node a b => rfl
  have hz := Z_ok n
  rw [hr] at hz
  have hw : ok false false (U n) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).2
  have he : U (n+1) = kid (H (U n)) := by
    unfold U
    rw [advance, hr, H_node, kid_put _ _ (by rw [nz_put]), kid_put _ _ (by rw [nz_H, hp])]
    rfl
  rw [he, arity hn]
  have pay := toll _ hw hp
  omega

def extra (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => extra i k + (d (i+k)-3)

theorem span (i k : Nat) (hi : 0 < i)
    (h : ∀ j < k, ¬visit (i+j)) :
    sz (U (i+k)) + k + 2 * extra i k ≤ sz (U i) := by
  induction k with
  | zero => simp [extra]
  | succ k ih =>
    have prev := ih (fun j hj => h j (by omega))
    have step := charge (n := i+k) (by omega) (h k (by omega))
    rw [extra, ← Nat.add_assoc i k 1]
    omega

theorem returnCost (n k : Nat) (hn : 0 < n) (hv : visit n)
    (h : ∀ j < k, ¬visit (n+1+j)) :
    n + 1 + k + 2 * extra (n+1) k ≤ 2*n := by
  have step := span (n+1) k (by omega) h
  have base := initial hn hv
  omega

#print axioms ReturnCost.returnCost

theorem exact_step {n : Nat} (hn : 0 < n) (hv : ¬visit n) (hd : d n ≤ 3) :
    sz (U (n+1)) + 1 = sz (U n) := by
  obtain ⟨r, hr⟩ := form hn
  rw [arity hn] at hd
  unfold visit at hv
  cases he : U n with
  | leaf => exact False.elim (hv he)
  | node a b =>
    rw [he, H_node, roots_put] at hd
    cases a with
    | node a c =>
      rw [H_node, roots_put] at hd
      omega
    | leaf =>
      unfold U
      rw [advance, hr, he, H_node, kid_put _ _ (nz_put _ _)]
      change sz (H b) + 1 = 0 + sz b + 1
      rw [sz_H, Nat.zero_add]

theorem exact_span (i k : Nat) (hi : 0 < i)
    (h : ∀ j < k, ¬visit (i+j)) (he : extra i k = 0) :
    sz (U (i+k)) + k = sz (U i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [extra] at he
    have prev := ih (fun j hj => h j (by omega)) (by omega)
    have step := exact_step (n := i+k) (by omega) (h k (by omega)) (by omega)
    rw [← Nat.add_assoc i k 1]
    omega

/-- If s is the next visit after a positive visit n, it cannot be 2n−1. -/
theorem noOneShort (n k : Nat) (hn : 0 < n) (hv : visit n)
    (h : ∀ j < k, ¬visit (n+1+j)) (hend : visit (n+1+k)) :
    n + 1 + k ≠ 2*n - 1 := by
  intro eq
  have bound := returnCost n k hn hv h
  have he : extra (n+1) k = 0 := by omega
  have ex := exact_span (n+1) k (by omega) h he
  unfold visit at hend
  rw [hend, sz] at ex
  have base := initial hn hv
  omega

#print axioms ReturnCost.noOneShort

theorem roots_append (l r : BT) : roots (fappend l r) = roots l + roots r := by
  induction l with
  | leaf => simp [fappend, roots]
  | node a b _ ih => rw [fappend, roots, ih, roots]; omega

theorem reflected_roots (t : BT) : roots (BT.refl t) = roots t := by
  induction t with
  | leaf => rfl
  | node a b _ ih => rw [BT.refl, roots_append, ih]; rfl

theorem d_eq (n : Nat) : d n = roots (seqT (n+1)) := reflected_roots _

theorem visit_iff (n : Nat) (hn : 0 < n) :
    visit n ↔ roots (seqT (n+1)) = 2 := by
  rw [← d_eq, arity hn, visit]
  cases U n with
  | leaf => exact iff_of_true rfl rfl
  | node a b =>
    rw [H_node, roots_put]
    constructor
    · intro h; cases h
    · intro h; omega

/-- After observing k nonvisits, allow at most the remaining budget. -/
theorem deadline (n k : Nat) (hn : 0 < n) (hv : visit n)
    (h : ∀ j < k, ¬visit (n+1+j)) :
    ∃ s, n+1+k ≤ s ∧ visit s ∧ s + 2 * extra (n+1) k ≤ 2*n := by
  have seek (i m : Nat) (hi : 0 < i) (hm : sz (U i) ≤ m) :
      ∃ s, i ≤ s ∧ visit s ∧ s ≤ i + sz (U i) := by
    induction m generalizing i with
    | zero =>
      by_cases hv' : visit i
      · exact ⟨i, Nat.le_refl i, hv', by omega⟩
      have pay := charge hi hv'
      omega
    | succ m ih =>
      by_cases hv' : visit i
      · exact ⟨i, Nat.le_refl i, hv', by omega⟩
      have pay := charge hi hv'
      obtain ⟨s, lo, hs, up⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨s, by omega, hs, by omega⟩
  have cost := span (n+1) k (by omega) h
  have base := initial hn hv
  obtain ⟨s, lo, hs, up⟩ := seek (n+1+k) _ (by omega) (Nat.le_refl _)
  exact ⟨s, lo, hs, by omega⟩

#print axioms ReturnCost.visit_iff
#print axioms ReturnCost.deadline

end ReturnCost
