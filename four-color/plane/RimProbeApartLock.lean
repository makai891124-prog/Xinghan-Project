import RimProbeApartOne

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

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {C : Finset S}

variable {r : Fin 5 → S} {a₀ : Hue}

theorem loopAtAll.section_path (k : loopAtAll R i) (m : Neighbours R)
    (a : edgeLegal (arcPorts R S) z) (b : edgeLegal (arcPorts R S) t)
    (d : z i ≠ t i) :
    ∃ u v : S, R i u ∧ R i v ∧ z u = t i ∧ t v = z i ∧
      connect (offPoint (forceArc R z t) i) u v := by
  obtain ⟨v,r,p⟩ := k z t a b d
  have j : v ≠ i := fun e => m.diff _ _ p.1 (congrArg Subtype.val e)
  obtain ⟨u,_,q,s⟩ := away_from_root r j
  exact ⟨u,v,q.1,m.back _ _ p.1,q.2.symm,p.2,s⟩

theorem loopAtAll.directions (k : loopAtAll R i) (m : Neighbours R)
    (a : edgeLegal (arcPorts R S) z) (b : edgeLegal (arcPorts R S) t)
    {c d : Hue} (g : Injective σ) (u : σ (t i) = c) (v : σ d = z i) (l : z i ≠ c) :
    ∃ j w : S, R i j ∧ R i w ∧ z j = c ∧ t w = d ∧
      connect (offPoint (forceArc R z (σ ∘ t)) i) j w := by
  obtain ⟨j,w,h,p,e,f,q⟩ :=
    k.section_path m a (recolour_legal m b g) (fun r => l (r.trans u))
  exact ⟨j,w,h,p,e.trans u,g (f.trans v.symm),q⟩

end Frontier

end Xinghan.Plane
