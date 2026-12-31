import RimProbeRiseWall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

lemma soloPaint.start (m : Neighbours R) (b : soloPaint R z x y)
    (h : i = x ∨ i = y) : ∃ a, soloPaint R z i a := by
  rcases h with rfl|rfl
  · exact ⟨_,b⟩
  exact ⟨_,b.rev m⟩

/-- Two lists with one error each can be spliced if and only if at least
    one of four directed incidences fails. -/
theorem twinChoice.iff (m : Neighbours R) (b : soloPaint R z x y)
    (c : soloPaint R t u v) :
    (∃ l, twinChoice z t l ∧ edgeLegal (arcPorts R S) l) ↔
      ¬crossedAll R z t x y u v := by
  constructor
  · rintro ⟨_,k,e⟩
    exact k.breaks m e b c
  intro h
  unfold crossedAll at h
  push Not at h
  obtain ⟨i,j,a,d,r⟩ := h
  obtain ⟨_,p⟩ := b.start m a
  obtain ⟨_,q⟩ := c.start m d
  exact ⟨_,copyOn.choice _ _ _,copyOn.success m p q
    (keepsArcs.reachable R z t i) (connect_refl _) r⟩

theorem CriticalNet.all_arcs (m : CriticalNet R S)
    (b : soloPaint R z x y) (c : soloPaint R t u v) :
    crossedAll R z t x y u v := by
  by_contra h
  obtain ⟨l,_,e⟩ := (twinChoice.iff m.simple b c).mpr h
  exact m.failure ((arcPorts.palette m.simple m.names).mp ⟨l,legalPanel.mem.mpr e⟩)

end Frontier

end Xinghan.Plane
