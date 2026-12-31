import RimProbeEvenFinish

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


theorem CutSite.component_test (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    let E := arcPorts R S
    (∀ u : Sector (gapEdges E r), Even (shadeCount E (regionFlip (gapEdges E r) u))) ↔
      ∃ y, edgeLegal E (shadeHue r y) :=
  (allEven.regions _ _).symm.trans (z.even_test g t)

theorem MaximalNet.odd_component [Fintype V] (z : MaximalNet R S)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    let E := arcPorts R S
    ∃ u : Sector (gapEdges E r), Odd (shadeCount E (regionFlip (gapEdges E r) u)) := by
  have k := z.site (arcPorts.mem.mp t.sits.1).1
  dsimp only
  by_contra w
  have v := not_exists.mp w
  have p : allEven (arcPorts R S) r := by
    rw [allEven.regions]
    intro u
    have j := v u
    rw [Nat.odd_iff] at j
    rw [Nat.even_iff]
    omega
  obtain ⟨w,h⟩ := (k.even_test g t).mp p
  exact z.failure ((arcPorts.palette z.simple z.names).mp ⟨_,legalPanel.mem.mpr h⟩)

end Frontier

end Xinghan.Plane
