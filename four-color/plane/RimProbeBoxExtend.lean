import RimProbeBoxLegal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable {w : Fin 5 → Hue}

theorem bandRow.legal [IsDomain K] (b : Hue ≃ K) (z i j k l m : Hue)
    (t : bandRow (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) (b z)
        (b i) (b j) (b k) (b l) (b m) ≠ 0) :
    bandOK w (beadRow i j k l m) z := by
  simp only [bandRow,mul_ne_zero_iff,spokeWeight.legal,←huePower.minus b,
    sub_ne_zero,ne_eq,b.injective.eq_iff] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,c⟩,p⟩,d⟩,q⟩,e⟩,r⟩,f⟩,s⟩,u⟩ := t
  constructor
  · apply five_all
    exact ⟨p,q,r,s,u⟩
  apply five_all
  exact ⟨a,c,d,e,f⟩

theorem bandOK.extend (g : rimCycleOK w) : ∃ z r, bandOK w r z := by
  obtain ⟨z,i,j,k,l,m,t⟩ := bandScore.any TwoBits.naming g
  exact ⟨z,_,bandRow.legal TwoBits.naming z i j k l m t⟩
end Frontier

end Xinghan.Plane
