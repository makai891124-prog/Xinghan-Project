import RimProbePortSplit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

theorem FullFan.natural_ring (h : FullFan R x p) (s : Neighbours R) :
    CanUse R Quad ↔ ∃ f, Proper (omitAt R x) f ∧ ∃ r, ringFills (portLabel (f ∘ p)) r := by
  constructor
  · intro y
    obtain ⟨g,m⟩ := palette_iff.mp y
    refine ⟨g,fun _ _ e => m _ _ e.2.2,ringFills.test.mpr ?_⟩
    exact port_absent.mpr ⟨g x,fun i => (m _ _ (h.spoke i)).symm⟩
  rintro ⟨g,m,e⟩
  obtain ⟨a,k⟩ := port_absent.mp (ringFills.test.mp e)
  refine split_paint (c:=a) s ?_ m
  intro v t
  obtain ⟨i,rfl⟩ := h.full _ t
  exact k i

theorem FullFan.star_only (h : FullFan R x p) (s : Neighbours R) :
    ¬CanUse R Quad ↔
      ∀ f, Proper (omitAt R x) f → ∃! r, ringFills (starPorts (portLabel (f ∘ p))) r := by
  rw [h.natural_ring s]
  constructor
  · intro e f b
    rcases ringFills.dichotomy ((h.omission s).good b) with k|k
    · exact (e ⟨_,b,k.1.exists⟩).elim
    exact k.1
  rintro e ⟨f,b,r,k⟩
  obtain ⟨u,v,_⟩ := e f b
  exact ringFills.not_both ((h.omission s).good b) k v
end Frontier

end Xinghan.Plane
