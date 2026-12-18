import Std

/-! An integer experiment inspired by the relative distribution of shifts.
Use the unnormalized positive parts; integer thresholds measure multiplicities.
No claim is made here about lattices or their completions. -/
namespace Threshold

def hinge (x s : Int) : Int := max (x - s) 0
def tail : List Int → Int → Int
  | [], _ => 0
  | x :: xs, s => hinge x s + tail xs s

theorem single_diff (x k : Int) :
    hinge x (k-1) - 2 * hinge x k + hinge x (k+1) = if x = k then 1 else 0 := by
  simp only [hinge, Int.max_def]
  split <;> split <;> split <;> split <;> omega

/-- A second difference measures just the mass at one integer. -/
theorem multiplicity (xs : List Int) (k : Int) :
    tail xs (k-1) - 2 * tail xs k + tail xs (k+1) = (xs.count k : Int) := by
  induction xs with
  | nil => simp [tail]
  | cons x xs ih =>
    simp only [tail, List.count_cons, beq_iff_eq]
    have he := single_diff x k
    by_cases h : x = k <;> simp [h] at he ⊢ <;> omega

theorem tail_perm {xs ys : List Int} (h : xs.Perm ys) (s : Int) : tail xs s = tail ys s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [tail, ih]
  | swap => simp only [tail]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- This identifies all shifts, including their multiplicities, up to reordering. -/
theorem identify (xs ys : List Int) :
    (∀ s, tail xs s = tail ys s) ↔ xs.Perm ys := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro k
    have hm := multiplicity xs k
    rw [h, h, h, multiplicity] at hm
    omega
  · exact tail_perm

def net (xs : List Int) := xs.sum
def energy (xs : List Int) := (xs.map fun x => x * x).sum

theorem opposed (t : Int) :
    net [t,-t] = 0 ∧ energy [t,-t] = 2 * (t*t) ∧ tail [t,-t] 0 = (t.natAbs : Int) := by
  simp [net, energy, tail, hinge, Int.max_def, Int.neg_mul, Int.mul_neg]
  split <;> split <;> omega

/-- The unnormalized first two moments and total mass still miss distinctions. -/
theorem moments_insufficient :
    net [-2,1,1] = net [-1,-1,2] ∧ energy [-2,1,1] = energy [-1,-1,2] ∧
    tail [-2,1,1] 1 ≠ tail [-1,-1,2] 1 := by decide

theorem lost_labels :
    (∀ s, tail [1,-1] s = tail [-1,1] s) ∧ ([1,-1] : List Int) ≠ [-1,1] := by
  exact ⟨tail_perm (List.Perm.swap _ _ []), by decide⟩

end Threshold
