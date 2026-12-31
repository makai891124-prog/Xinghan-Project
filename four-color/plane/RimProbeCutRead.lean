import RimProbeCutSlice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

lemma markCube.zeroKey (A : Finset (V → Bool)) :
    markCube A (fun _ => false) = cubeTotal A := by
  have e (r : V → Bool) : shadeMix r (fun _ => false) = r := by funext i; simp [shadeMix]
  unfold markCube cubeTotal
  apply Finset.sum_congr rfl
  intro r _
  rw [e]
  ring

theorem cubeTotal.count (A : Finset (V → Bool)) :
    cubeTotal A = (∑ x ∈ A, ((mixSlice A x).card:ℤ)) * (2:ℤ)^Fintype.card V := by
  rw [←markCube.zeroKey,markCube.read]
  simp [signRow,bitSign]

theorem markCube.bound (A : Finset (V → Bool)) (p : V → Bool) :
    |markCube A p| ≤ cubeTotal A := by
  rw [markCube.read,cubeTotal.count,abs_mul,abs_of_pos (show 0 < (2:ℤ)^Fintype.card V by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  have v (a b) : |bitSign a b| = 1 := by unfold bitSign; split <;> decide
  have c : |signRow x p| = 1 := by simp [signRow,Finset.abs_prod,v]
  rw [abs_mul,c,one_mul,abs_of_nonneg (by positivity)]

theorem markCube.detect (A : Finset (V → Bool)) (p : V → Bool) (g : markCube A p ≠ 0) :
    0 < cubeTotal A :=
  (abs_pos.mpr g).trans_le (markCube.bound A p)
end Frontier

end Xinghan.Plane
