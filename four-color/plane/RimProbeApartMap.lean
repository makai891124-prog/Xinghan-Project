import RimProbeApartReal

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

variable {v₀ : V} {p : Fin 5 → V} {a₁ b₁ c₁ d₃ : Fin 5}
variable {f g : ↥(S.erase v₀) → Hue}

variable [Fintype V]

theorem FullFan.every_loop (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R) (i : Fin 5) :
    CanUse R Quad ∨ loopAtAll R (h.portRing m s i) := by
  by_cases r : CanUse R Quad
  · exact .inl r
  exact .inr ((loopAtAll.iff m).mpr fun _ b => (h.sight m s d b i).resolve_left r)

theorem FullFan.deleted_route (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R) (i : Fin 5)
    (a : edgeLegal (arcPorts R (S.erase v₀)) f)
    (b : edgeLegal (arcPorts R (S.erase v₀)) g)
    {c t : Hue} (j : f (h.portRing m s i) ≠ c) (l : g (h.portRing m s i) ≠ t) :
    let w := h.portRing m s i
    CanUse R Quad ∨ ∃ σ : Hue → Hue, Injective σ ∧ σ (g w) = c ∧ σ t = f w ∧
      ∃ r y : ↥(S.erase v₀), R w r ∧ R w y ∧ f r = c ∧ g y = t ∧
        connect (offPoint (forceArc R f (σ ∘ g)) w) r y := by
  intro w
  exact (h.every_loop m s d i).imp_right fun k => k.arbitrary m a b j l

end Frontier

end Xinghan.Plane
