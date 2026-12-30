import TreeIncidence

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

lemma pay_pairs (G : Finset Shape) :
    (∑ q ∈ G ×ˢ G, overlap q.1 q.2) = ∑ q ∈ pairs G, overlap q.1 q.2 := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q h k
  exact Nat.eq_zero_of_not_pos (fun t => k (Finset.mem_filter.mpr ⟨h,overlap_iff.mp t⟩))

lemma second_upper (k : uniform G m) :
    (∑ q ∈ G ×ˢ G, overlap q.1 q.2) ≤ (accepted (m+1)).card * (3 * 2^m) := by
  rw [pay_pairs]
  have v (q) (h : q ∈ pairs G) : overlap q.1 q.2 ≤ 3 * 2^m := by
    have t := k _ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    rw [←t,←menu_size]
    exact Finset.card_le_card Finset.inter_subset_left
  have y := Finset.sum_le_card_nsmul (pairs G) (fun q => overlap q.1 q.2) (3 * 2^m) v
  rw [smul_eq_mul] at y
  exact y.trans (Nat.mul_le_mul_right _ (pair_accepted k))

/-- This bound is unconditional. Its exponential base is still too small. -/
theorem fraction_floor (k : uniform G m) :
    G.card^2 * 2^m ≤ (accepted (m+1)).card * 3^m := by
  have t := (second_lower k).trans (Nat.mul_le_mul_left _ (second_upper k))
  have p : 0 < 9 * 2^m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = (G.card * (3 * 2^m))^2 := by ring
    _ ≤ _ := t
    _ = _ := by ring

theorem unconditional (m : ℕ) :
    32^m ≤ 3^m * (m+1)^4 * (accepted (m+1)).card := by
  have a := Nat.pow_le_pow_left (lot_lower m) 2
  have b := fraction_floor (lot_deg m)
  calc
    _ = (4^m)^2 * 2^m := by rw [pow_right_comm,←mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ = (lot m).card^2 * 2^m * (m+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b
    _ = _ := by ring

end Canopy

end Xinghan.Plane
