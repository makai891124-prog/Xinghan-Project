import RimProbeArmBelt

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

variable [Fintype I]

theorem beltBase.joined (b : Hue ≃ K) (s : I → I) (onto : Surjective s) (f : Belt I → Hue) :
    edgeReading (beltBase s) b f * (∏ i, checkSide b (f ∘ beltGate s i)) =
      ∏ i, pegTerm (b ∘ f) i := by
  let v := b ∘ f
  let P := fun i => rowIn (v northPeg) (v southPeg) (v (upperPeg i)) (v (leftPeg i))
    (v (rightPeg i))
  let Q := fun i => rowOut (v northPeg) (v (upperPeg i)) (v (leftPeg i))
  have q : (∏ i, Q (s i)) = (∏ i, Q i) :=
    Fintype.prod_bijective s (Fintype.bijective_iff_surjective_and_card _ |>.mpr ⟨onto,rfl⟩)
      _ _ (fun _ => rfl)
  simp only [beltBase.product,armTest.read]
  rw [←Finset.prod_mul_distrib]
  trans ∏ i, P i * Q (s i)
  · apply Finset.prod_congr rfl
    intro i _
    exact rowEdge.cut _ _ _ _ _ _ _
  rw [Finset.prod_mul_distrib,q,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact rowIn.join b _ _ _ _ _
end Frontier

end Xinghan.Plane
