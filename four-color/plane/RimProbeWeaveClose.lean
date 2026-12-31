import RimProbeWeaveRing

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

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {I : Finset Hue} {f g : S → Hue}

theorem panelFill.contacts (m : Neighbours R) (k : panelFill R z I f) (l : panelFill R t I g)
    (q : shutIn R F (splitCost z t I f g))
    (e : x ∉ F) (h : y ∉ F)
    (p : closestSolo R (refillPanel z I f) (refillPanel t I g) x y x y)
    (a : refillPanel z I f x ≠ refillPanel t I g x) : touchesBoth R z t I F := by
  have sub : F ⊆ edits (refillPanel z I f) (refillPanel t I g) := by
    intro i r
    have s := q.2.1 r
    rw [←panelFill.edits_on] at s
    exact (Finset.mem_inter.mp s).2
  constructor
  · obtain ⟨i,u,j,v,d,r⟩ := p.leave m a q.1 sub e h
    have b := splitCost.boundary q u r.1 v d
    have c := (splitCost.mem.mp (q.2.1 u)).1.2
    have s : z j ∈ I := k.member.mp (r.2 ▸ l.member.mpr c)
    exact ⟨i,u,j,r.1,s,fun w => b (jointPanel.mem.mpr ⟨s,w⟩)⟩
  obtain ⟨i,u,j,v,d,r⟩ := p.enter m a q.1 sub e h
  have b := splitCost.boundary q u (m.back _ _ r.1) v d
  have c := (splitCost.mem.mp (q.2.1 u)).1.1
  have s : t j ∈ I := l.member.mp (r.2.symm ▸ k.member.mpr c)
  exact ⟨i,u,j,m.back _ _ r.1,s,fun w => b (jointPanel.mem.mpr ⟨w,s⟩)⟩
end Frontier

end Xinghan.Plane
