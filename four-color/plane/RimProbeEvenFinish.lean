import RimProbeEvenPair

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

theorem allEven.regions (E : Finset (V × V)) (x : V → Bool) :
    allEven E x ↔ ∀ u : Sector (gapEdges E x),
      Even (shadeCount E (regionFlip (gapEdges E x) u)) := by
  refine ⟨fun v u => v _ (regionFlip.fixed u),?_⟩
  intro g y k
  let H := gapEdges E x
  let _ := Fintype.ofFinite (Sector H)
  let f : Sector H → Bool := (fixedRows.chosen E x).symm ⟨y,k⟩
  let U := Finset.univ.filter fun u => f u = true
  have b : regionUnion H U = y := by
    funext i
    have a : f (sectorAt H i) = y i := rfl
    simp [regionUnion,U,a]
  rw [←b]
  exact regionUnion.even E H g U

end Frontier

end Xinghan.Plane
