import TreeProbeCost

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {u₀ u₁ u₂ : ℕ}

lemma valid_stake (h : p ∈ accepted n) :
    coins n p = 4 * (unitSize n)^n := by
  obtain ⟨a,T,U,d,_,rfl⟩ := accepted_iff.mp h
  rw [paired_len d] at a
  rw [coin_pair d (by omega),a]

lemma probe_budget (h : 0 < k) :
    4 * (∑ p ∈ accepted (3*k), (probe k p)^2) ≤ 102380^k := by
  have d : 1 ≤ 3*k := by omega
  have t : 0 < unitSize (3*k) ^ (3*k) := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ t
  calc
    _ = ∑ p ∈ accepted (3*k), coins (3*k) p * (probe k p)^2 := by
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p e => ?_)
      rw [valid_stake e]
      ring
    _ ≤ ∑ p ∈ pool (3*k) (3*k), coins (3*k) p * (probe k p)^2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := stored_cost d k

lemma count_only (f : Stamp → ℕ) (z : ∀ p, amount p = 0 → f p = 0) (n : ℕ) :
    (∑ p ∈ accepted n, f p) = ∑ p ∈ pool n n, f p := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p h g
  exact z p (Nat.eq_zero_of_not_pos (fun t => g (Finset.mem_filter.mpr ⟨h,amount_iff.mp t⟩)))

def readsTotal (n : ℕ) := ∑ p ∈ accepted n, amount p
def readsSquares (n : ℕ) := ∑ p ∈ accepted n, (amount p)^2

/-- Loss in the ordinary Cauchy bound on the full ensemble. The
    coefficients 102380 and 102400 are distinct already at length 3. -/
theorem unavoidable_loss (h : 0 < k) :
    4 * (readsTotal (3*k))^2 * 25^k ≤ 102380^k * readsSquares (3*k) := by
  have s := Finset.sum_mul_sq_le_sq_mul_sq (accepted (3*k)) (amount) (probe k)
  have e : (∑ p ∈ accepted (3*k), amount p * probe k p) = readsTotal (3*k) * 5^k := by
    rw [count_only _ (fun p a => by rw [a,zero_mul]),probe_sum (by omega),readsTotal,
      count_only amount (fun _ a => a)]
  rw [e,mul_pow,pow_right_comm (5:ℕ)] at s
  calc
    _ = 4 * ((readsTotal (3*k))^2 * (5^2)^k) := by rw [mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ s
    _ = (4 * (∑ p ∈ accepted (3*k), (probe k p)^2)) * readsSquares (3*k) := by
      rw [readsSquares]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (probe_budget h)

end Canopy

end Xinghan.Plane
