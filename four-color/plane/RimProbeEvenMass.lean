import RimProbeEvenPairs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def loopValue (E : Finset (V × V)) (t : ℕ) (a : ℤ) :=
  ∑ i ∈ Finset.range (2*t+1), a^i * loopMass E t i

theorem loopValue.split (E : Finset (V × V)) (t : ℕ) (a : ℤ) :
    loopValue E t a =
      ∑ x ∈ shadeSet E t, ∑ z ∈ fixedRows E x, a ^ shadeCount E z := by
  unfold loopValue loopMass
  simp only [Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x p
  have l (i : ℕ) : a ^ i * (loopSlice E x i).card =
      ∑ z ∈ fixedRows E x, if shadeCount E z = i then a^i else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z q
  have k := fixedRows.size (shadeSet.mem.mp p) q
  have m : shadeCount E z ∈ Finset.range (2*t+1) := Finset.mem_range.mpr (by omega)
  simp [m]

theorem loopValue.minus (E : Finset (V × V)) (t : ℕ) :
    loopValue E t (-1) = evenTrace E t := by
  rw [loopValue.split]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro z _
  rcases Nat.even_or_odd (shadeCount E z) with a|a
  · rw [a.neg_one_pow]
    exact (ite_eq_left a).symm
  rw [a.neg_one_pow]
  have p : ¬Even (shadeCount E z) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at a; omega
  exact (ite_eq_right p).symm

end Frontier

end Xinghan.Plane
