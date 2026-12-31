import RimProbeEvenStable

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


theorem CutSite.even_test (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    allEven (arcPorts R S) r ↔
      ∃ y, edgeLegal (arcPorts R S) (shadeHue r y) := by
  obtain ⟨a,d⟩ := arcPorts.full_bound z.simple z.drawn z.names z.port_size
  refine ⟨fun k => z.finish g t ((allEven.ratio a d (shadeSet.mem.mp g) t).mp k),?_⟩
  rintro ⟨y,p⟩
  exact fixedRows.valid a d p

theorem CutSite.even_path (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (l : aroundPair R S e.1.val e.2.val = {u.val,v.val}) :
    allEven (arcPorts R S) r ↔ joinedAcross R r e.1 u v := by
  obtain ⟨a,d⟩ := arcPorts.full_bound z.simple z.drawn z.names z.port_size
  exact (allEven.ratio a d (shadeSet.mem.mp g) t).trans (z.tilt g t l)

end Frontier

end Xinghan.Plane
