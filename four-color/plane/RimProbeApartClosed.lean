import RimProbeApartExit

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

lemma rimLocked.alone {i j : Fin 5} (h : rimLocked R r z) (a : rimAlone r z i)
    (b : rimAlone r z j) (g : Injective σ) (e : σ (z (r j)) = z (r i)) :
    connect (stepPaint R z σ) (r i) (r j) :=
  (h σ g _).same a b g e

lemma rimLocked.swap {i j : Fin 5} (h : rimLocked R r z) (a : rimAlone r z i)
    (b : rimAlone r z j) :
    connect (stepPaint R z (Equiv.swap (z (r i)) (z (r j)))) (r i) (r j) :=
  h.alone a b (Equiv.swap _ _).injective (Equiv.swap_apply_right _ _)

lemma rimLocked.all_read (h : rimLocked R r z) : Surjective (z ∘ r) := by
  intro a
  obtain ⟨i,_,k,_⟩ := h id injective_id a
  exact ⟨i,k⟩

variable {v₀ : V} {p : Fin 5 → V}
variable {f : ↥(S.erase v₀) → Hue}

theorem FullFan.locked_or_fill (h : FullFan R v₀ p) (m : Neighbours R) (s : CoversNames R S)
    (b : edgeLegal (arcPorts R (S.erase v₀)) f) :
    CanUse R Quad ∨ rimLocked R (h.portRing m s) f := by
  by_cases g : CanUse R Quad
  · exact .inl g
  exact .inr fun _ k a => (h.path_of_relabel m s b b a k).resolve_left g

end Frontier

end Xinghan.Plane
