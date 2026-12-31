import RimProbeCutChange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {e j : V × V}

theorem cutRepair.move (r : cutRepair E x e) (d : j ≠ e) :
    cutRepair E x j ↔ ∃ z, interiorCut E x z = {e,j} := by
  obtain ⟨y,h⟩ := r
  constructor
  · rintro ⟨g,t⟩
    refine ⟨shadeMix y g,?_⟩
    ext a
    rw [interiorCut.difference,h,t]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  rintro ⟨z,a⟩
  refine ⟨shadeMix y z,?_⟩
  ext i
  rw [uncovered.change,h,a]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind

theorem cutRepair.finish (r : cutRepair E x e) :
    (∃ w, edgeLegal E (shadeHue x w)) ↔ ∃ z, interiorCut E x z = {e} := by
  obtain ⟨y,h⟩ := r
  constructor
  · rintro ⟨w,p⟩
    refine ⟨shadeMix y w,?_⟩
    ext a
    rw [interiorCut.difference,h,uncovered.none.mpr p]
    simp
  rintro ⟨z,a⟩
  refine ⟨shadeMix y z,uncovered.none.mp ?_⟩
  ext i
  rw [uncovered.change,h,a]
  simp
end Frontier

end Xinghan.Plane
