import RimProbeApartUnion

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

theorem FullFan.thread_conflict (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (a : a₁ < b₁) (b : b₁ < c₁) (c : c₁ < d₃)
    (l : rimLocked R (h.portRing m s) f) (k : rimLocked R (h.portRing m s) g)
    (u : rimAlone (h.portRing m s) f a₁) (v : rimAlone (h.portRing m s) f c₁)
    (y : rimAlone (h.portRing m s) g b₁) (q : rimAlone (h.portRing m s) g d₃)
    (r : fourHeld (h.portRing m s) f g a₁ b₁ c₁ d₃) :
    let e := h.portRing m s
    ∃ w ∈ edits f g, (f w = f (e a₁) ∨ f w = f (e c₁)) ∧
      (g w = g (e b₁) ∨ g w = g (e d₃)) ∧
      onThread (stepPaint R f (Equiv.swap (f (e a₁)) (f (e c₁)))) (e a₁) (e c₁) w ∧
      onThread (stepPaint R g (Equiv.swap (g (e b₁)) (g (e d₃)))) (e b₁) (e d₃) w := by
  intro e
  obtain ⟨w,i,j⟩ := h.threads_meet m s d a b c (fun _ _ u => u.1)
    (fun _ _ u => u.1) (l.swap u v) (k.swap y q)
  exact ⟨w,edits.mem.mpr (r.disagree i.swaps j.swaps),i.swaps,j.swaps,i,j⟩

end Frontier

end Xinghan.Plane
