import RimProbeApartSwap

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

def fullSight (R : V → V → Prop) (z : S → Hue) (i : S) :=
  ∀ a, z i ≠ a → ∃ j : S, R i j ∧ z j = a

theorem FullFan.sight (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (b : edgeLegal (arcPorts R (S.erase v₀)) f) (i : Fin 5) :
    CanUse R Quad ∨ fullSight R f (h.portRing m s i) := by
  by_cases r : CanUse R Quad
  · exact .inl r
  right
  intro a e
  by_contra n
  push Not at n
  apply r
  exact h.only_one m s d b (edgeLegal.change m b _ _ n) i
    (by rwa [Function.update_self]) (fun _ u => (Function.update_of_ne u _ _).symm)

theorem FullFan.sight_critical (h : FullFan R v₀ p) (m : CriticalNet R S)
    (b : edgeLegal (arcPorts R (S.erase v₀)) f) (i : Fin 5) :
    fullSight R f (h.portRing m.simple m.names i) :=
  (h.sight m.simple m.names m.drawn b i).resolve_left m.failure

end Frontier

end Xinghan.Plane
