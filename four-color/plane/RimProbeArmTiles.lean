import RimProbeArmSheet

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

variable [Fintype I]

def armTile (b : Hue ≃ K) (a h : K) (u : Hue × Hue × Hue) :=
  oneRow a h (b u.1) (b u.2.1) (b u.2.2)

lemma armTile.fold (b : Hue ≃ K) (a h : K) :
    (∑ u, armTile b a h u) = a+h := by
  rw [Fintype.sum_prod_type]
  trans ∑ i, ∑ j, ∑ k, oneRow a h (b i) (b j) (b k)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    rfl
  exact oneRow.sum b a h

theorem beltAssembly.poles (b : Hue ≃ K) (s : I → I) (onto : Surjective s) (d : ℕ) :
    fieldMoment (beltAssembly s) (legalPanel (beltAssembly s)) (sideMark d) b =
      ∑ i, ∑ j, b i ^ 3 * b j ^ d * (b i + b j) ^ Fintype.card I := by
  rw [beltAssembly.sum b s onto,←Equiv.sum_comp beltChart,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ f : I → Hue × Hue × Hue,
    b i ^ 3 * b j ^ d * ∏ u, armTile b (b i) (b j) (f u)) = _
  rw [←Finset.mul_sum,←Fintype.prod_sum (fun (_ : I) => armTile b (b i) (b j))]
  simp [armTile.fold]
end Frontier

end Xinghan.Plane
