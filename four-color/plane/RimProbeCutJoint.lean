import RimProbeCutOrtho

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

def signScan (A : Finset (V → Bool)) (r : V → Bool) :=
  ∑ x ∈ A, signRow x r

theorem signScan.one (A : Finset (V → Bool)) (x : V → Bool) :
    (∑ r, signRow x r * signScan A r) =
      if x ∈ A then (2 : ℤ)^Fintype.card V else 0 := by
  simp only [signScan,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [signRow.ortho]

theorem signScan.pair (B C : Finset (V → Bool)) (x : V → Bool) :
    (∑ r, signRow x r * signScan B r * signScan C r) =
      ∑ y ∈ B, if shadeMix x y ∈ C then (2 : ℤ)^Fintype.card V else 0 := by
  have e (r) : signRow x r * signScan B r * signScan C r =
      ∑ y ∈ B, signRow (shadeMix x y) r * signScan C r := by
    simp only [←signRow.mix,←Finset.sum_mul,←Finset.mul_sum,signScan]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [signScan.one]

def jointSize (A B C : Finset (V → Bool)) : ℕ :=
  ((A ×ˢ B).filter fun p => shadeMix p.1 p.2 ∈ C).card

theorem signScan.triple (A B C : Finset (V → Bool)) :
    (∑ r, signScan A r * signScan B r * signScan C r) =
      jointSize A B C * (2 : ℤ)^Fintype.card V := by
  have e (r) : signScan A r * signScan B r * signScan C r =
      ∑ x ∈ A, signRow x r * signScan B r * signScan C r := by
    simp only [←Finset.sum_mul,signScan]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [signScan.pair]
  trans ∑ p ∈ A ×ˢ B, if shadeMix p.1 p.2 ∈ C then (2:ℤ)^Fintype.card V else 0
  · rw [Finset.sum_product]
  simp [←Finset.sum_filter,jointSize]
end Frontier

end Xinghan.Plane
