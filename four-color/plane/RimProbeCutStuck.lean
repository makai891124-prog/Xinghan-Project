import RimProbeCutSlide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

theorem cutRepair.no_single [Fintype V] (u : ¬ (legalPanel E).Nonempty)
    {e : V × V} (r : cutRepair E x e) (z : V → Bool) :
    interiorCut E x z ≠ {e} := by
  intro h
  obtain ⟨w,k⟩ := r.finish.mpr ⟨z,h⟩
  exact u ⟨_,legalPanel.mem.mpr k⟩

theorem MaximalNet.unavoidable [Fintype V] (z : MaximalNet R S)
    {e : S × S} (d : e ∈ arcPorts R S) :
    let A := arcPorts R S
    ∃ x ∈ shadeSet A (S.card-2), cutRepair A x e ∧
      (∀ y, interiorCut A x y ≠ {e}) ∧
      ∀ j ≠ e, cutRepair A x j ↔ ∃ y, interiorCut A x y = {e,j} := by
  obtain ⟨x,u,a⟩ := z.cut_repair d
  have g := mt (arcPorts.palette z.simple z.names).mp z.failure
  refine ⟨x,u,a,cutRepair.no_single g a,?_⟩
  intro j v
  simpa only [Finset.ext_iff,Finset.mem_insert,Finset.mem_singleton] using cutRepair.move a v
end Frontier

end Xinghan.Plane
