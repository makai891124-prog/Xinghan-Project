import RimProbeApartFail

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

lemma FullFan.room_iff (h : FullFan R v₀ p) (m : Neighbours R) (s : CoversNames R S)
    (i : Fin 5) :
    sideRoom R v₀ (p i) ↔ ¬loopAtAll R (h.portRing m s i) := by
  rw [←twoRoom.iff m]
  exact ⟨sideRoom.in_disk (h.portRing m s i),twoRoom.out_disk s (h.portRing m s i)⟩

theorem FullFan.from_room [Fintype V] (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R) {w : V} (e : R v₀ w) (q : sideRoom R v₀ w) :
    CanUse R Quad := by
  obtain ⟨i,rfl⟩ := h.full _ e
  exact (h.every_loop m s d i).resolve_right ((h.room_iff m s i).mp q)

lemma FullFan.no_room [Fintype V] (h : FullFan R v₀ p) (m : CriticalNet R S)
    {w : V} (e : R v₀ w) : ¬sideRoom R v₀ w :=
  fun q => m.failure (h.from_room m.simple m.names m.drawn e q)

end Frontier

end Xinghan.Plane
