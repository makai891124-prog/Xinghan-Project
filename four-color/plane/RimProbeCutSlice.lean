import RimProbeCutNear

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

def mixSlice (A : Finset (V → Bool)) (x : V → Bool) :=
  A.filter fun y => shadeMix x y ∈ A

theorem signScan.fiber (A : Finset (V → Bool)) (x : V → Bool) :
    (∑ r, signRow x r * signScan A r ^ 2) =
      (mixSlice A x).card * (2 : ℤ)^Fintype.card V := by
  simp only [pow_two,←mul_assoc]
  rw [signScan.pair]
  simp [←Finset.sum_filter,mixSlice]

def markCube (A : Finset (V → Bool)) (p : V → Bool) :=
  ∑ r, signScan A (shadeMix r p) * signScan A r ^ 2

theorem markCube.read (A : Finset (V → Bool)) (p : V → Bool) :
    markCube A p = (∑ x ∈ A, signRow x p * (mixSlice A x).card) *
      (2:ℤ)^Fintype.card V := by
  unfold markCube
  have e (r) : signScan A (shadeMix r p) * signScan A r ^ 2 =
      ∑ x ∈ A, signRow x p * (signRow x r * signScan A r ^ 2) := by
    rw [show signScan A (shadeMix r p) = ∑ x ∈ A, signRow x (shadeMix r p) from rfl,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [signRow.add]
    ring
  simp only [e]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.mul_sum,signScan.fiber,mul_assoc]
end Frontier

end Xinghan.Plane
