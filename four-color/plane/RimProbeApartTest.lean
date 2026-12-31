import RimProbeApartHole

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

theorem twoRoom.iff (m : Neighbours R) : twoRoom R i ↔ ¬loopAtAll R i := by
  constructor
  · exact fun r g => r.can_choose m ((forcesHere.iff m).mpr g)
  intro k
  rw [loopAtAll.iff m,alwaysSees] at k
  unfold fullSight at k
  push Not at k
  obtain ⟨z,b,a,e,h⟩ := k
  have u := (arcPorts.proper m).mp b
  exact ⟨z,_,_,e,fun j w _ _ => u j w,fun j r => ⟨(u _ _ r).symm,h j r⟩⟩

variable {v₀ : V} {p : Fin 5 → V}

theorem FullFan.two_free [Fintype V] (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R) {i : Fin 5}
    (q : twoRoom R (h.portRing m s i)) : CanUse R Quad :=
  (h.every_loop m s d i).resolve_right ((twoRoom.iff m).mp q)

end Frontier

end Xinghan.Plane
