import TreeBills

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

def remainderWords (D : ℕ) := ((pool D 3).erase highBlock).erase lowBlock

lemma sum_triple (d : 1 ≤ D) (f : Stamp → ℕ) :
    (∑ x ∈ pool D 3, f x) =
      (∑ x ∈ remainderWords D, f x) + f lowBlock + f highBlock := by
  obtain ⟨h,k⟩ := in_both d
  rw [remainderWords,Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨block_distinct.symm,k⟩),
    Finset.sum_erase_add _ _ h]

lemma price_triple (d : 1 ≤ D) (f : Stamp → ℕ) (a b c : ℕ) :
    (∑ x ∈ pool D 3, f x * tariff a b c x) =
      (∑ x ∈ remainderWords D, f x) * c + f lowBlock * b + f highBlock * a := by
  have r (x) (h : x ∈ remainderWords D) : tariff a b c x = c := by
    obtain ⟨i,k⟩ := Finset.mem_erase.mp h
    simp [tariff,i,(Finset.mem_erase.mp k).1]
  rw [sum_triple d,Finset.sum_mul]
  congr 2
  · exact Finset.sum_congr rfl (fun x h => congrArg (f x * ·) (r x h))

lemma price_one (d : 1 ≤ D) (f : Stamp → ℕ)
    (m : f highBlock * u₀ + f lowBlock * u₁ = (f highBlock + f lowBlock) * u₂) :
    (∑ x ∈ pool D 3, f x * tariff u₀ u₁ u₂ x) =
    (∑ x ∈ pool D 3, f x) * u₂ := by
  rw [price_triple d,sum_triple d,add_assoc,add_comm (f lowBlock * _),m,
    add_assoc,add_comm (f lowBlock),←add_mul]

lemma price_le (d : 1 ≤ D) (f : Stamp → ℕ)
    (m : f highBlock * u₀ + f lowBlock * u₁ ≤ (f highBlock + f lowBlock) * u₂) :
    (∑ x ∈ pool D 3, f x * tariff u₀ u₁ u₂ x) ≤
    (∑ x ∈ pool D 3, f x) * u₂ := by
  rw [price_triple d,sum_triple d,add_assoc,add_comm (f lowBlock * _),
    add_assoc,add_comm (f lowBlock),add_mul]
  exact Nat.add_le_add_left m _

lemma price_square (p : Stamp) (a b c : ℕ) :
    (tariff a b c p)^2 = tariff (a^2) (b^2) (c^2) p := by
  unfold tariff
  split_ifs <;> rfl

lemma bill_square (p : Stamp) (a b c k : ℕ) :
    (bill (tariff a b c) k p)^2 = bill (tariff (a^2) (b^2) (c^2)) k p := by
  induction k generalizing p with
  | zero => simp [bill]
  | succ k ih => rw [bill,mul_pow,price_square,ih,bill]

end Canopy

end Xinghan.Plane
