import RimProbeApartSwitch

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

theorem FullFan.thread_away (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (l : rimLocked R (h.portRing m s) f) (k : rimLocked R (h.portRing m s) g)
    (a : rimCycleOK (f ∘ h.portRing m s)) (b : rimCycleOK (g ∘ h.portRing m s))
    (e : heldTail (h.portRing m s) f g)
    (u : f (h.portRing m s 0) = f (h.portRing m s 2)) :
    let r := h.portRing m s
    ∃ w ∈ edits f g, (∀ i, w ≠ r i) ∧
      (f w = f (r 1) ∨ f w = f (r 3)) ∧ (g w = g (r 2) ∨ g w = g (r 4)) := by
  intro r
  obtain ⟨_,b₁,b₃,c₂,c₄⟩ := e.sides l k a b u
  have y := e.separate l k
  obtain ⟨w,v,q,j,_⟩ := h.thread_conflict m s d (by decide) (by decide)
    (by decide) l k b₁ b₃ c₂ c₄ y
  exact ⟨w,v,e.off_rim u y v q,q,j⟩

theorem FullFan.thread_moves (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (l : rimLocked R (h.portRing m s) f) (k : rimLocked R (h.portRing m s) g)
    (a : rimCycleOK (f ∘ h.portRing m s)) (b : rimCycleOK (g ∘ h.portRing m s))
    (e : heldTail (h.portRing m s) f g) :
    ∃ w ∈ edits f g, ∀ i, w ≠ h.portRing m s i := by
  rcases e.doubled l k a with u|u
  · obtain ⟨w,v,q,_⟩ := h.thread_away m s d l k a b e u
    exact ⟨w,v,q⟩
  have v : g (h.portRing m s 0) = g (h.portRing m s 2) :=
    (e.mirror.doubled k l b).resolve_right
      (fun t => e.1 (u.trans ((e.2 _ (by decide)).trans t.symm)))
  obtain ⟨w,j,q,_⟩ := h.thread_away m s d k l b a e.mirror v
  exact ⟨w,by rw [edits.swap f g] at j;exact j,q⟩

end Frontier

end Xinghan.Plane
