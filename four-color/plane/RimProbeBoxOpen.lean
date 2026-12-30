import RimProbeBoxFloor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [Fintype V] [Fintype I]

theorem tipCount.any (E : Finset (V × V)) :
    (legalPanel E).Nonempty ↔
      ∃ m, tipCount E.toList m % 2 = 1 ∧ dotBudget (∑ v, m v) ≤ (legalPanel E).card ∧
        ∀ v, m v ≤ 3 := by
  constructor
  · intro s
    have l (f) (u : f ∈ legalPanel E) := edgeReading.good TwoBits.naming.injective
      ((legalPanel.closed E).legal f u)
    obtain ⟨m,d,k,g,_⟩ := sampleSum.detect TwoBits.naming.injective
      (edgeReading E TwoBits.naming) s l
    exact ⟨m,(fieldMoment.parity E m TwoBits.naming).mp d,k,g⟩
  rintro ⟨m,u,_⟩
  exact tipCount.sound TwoBits.naming u

theorem bandGraph.lifts (t : gateApart p) (h : willFit E p) :
    (legalPanel (bandGraph E p)).Nonempty ↔ (legalPanel E).Nonempty := by
  constructor
  · rintro ⟨f,w⟩
    refine ⟨fun v => f (.inl v),legalPanel.mem.mpr ?_⟩
    intro e k
    apply (legalPanel.mem.mp w) (.inl e.1,.inl e.2)
    exact Finset.mem_image.mpr ⟨.inl ⟨e,k⟩,Finset.mem_univ _,rfl⟩
  intro s
  obtain ⟨m,y,_⟩ := (tipCount.any E).mp s
  exact tipCount.sound TwoBits.naming ((bandGraph.transfer t h m).mpr y)
end Frontier

end Xinghan.Plane
