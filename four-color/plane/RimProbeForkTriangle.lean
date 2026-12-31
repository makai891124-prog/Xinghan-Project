import RimProbeForkTilt

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


variable {A B C D : Finset V}


/-- The contribution of an ordered triangle. We work in characteristic
    two so unordered pairs repeated in both orders cancel. -/
def triPin (R : V → V → Prop) (i j k : V) : TwoBits :=
  if R i j ∧ R j k ∧ R i k then 1 else 0

def triMass (R : V → V → Prop) (A B C : Finset V) : TwoBits :=
  ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, triPin R i j k

lemma triPin.left (z : Neighbours R) (i j k : V) :
    triPin R i j k = triPin R j i k := by
  have a : R i j ↔ R j i := ⟨z.back _ _,z.back _ _⟩
  simp [triPin,a,and_comm]

lemma triPin.right (z : Neighbours R) (i j k : V) :
    triPin R i j k = triPin R i k j := by
  have a : R j k ↔ R k j := ⟨z.back _ _,z.back _ _⟩
  simp [triPin,a,and_comm,and_left_comm]

theorem triMass.left (z : Neighbours R) (A B C : Finset V) :
    triMass R A B C = triMass R B A C := by
  unfold triMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => triPin.left z j i k

end Frontier

end Xinghan.Plane
