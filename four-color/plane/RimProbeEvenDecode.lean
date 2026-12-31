import RimProbeEvenKeys

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.equivalent (p : FlatPrint R S G k) (h : G.PlainCubic)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (g : maximalBits (arcPorts R S) (S.card-2) r) :
    allEven (arcPorts R S) r ↔ ∃ w, edgeLegal (arcPorts R S) (shadeHue r w) := by
  refine ⟨p.complete h d g,?_⟩
  rintro ⟨w,a⟩
  obtain ⟨c,q⟩ := arcPorts.full_bound p.simple (use_drawing p.draw) p.names d
  exact fixedRows.valid c q a

end Frontier

end Xinghan.Plane
