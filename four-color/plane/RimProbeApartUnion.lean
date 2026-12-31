import RimProbeApartForce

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

lemma onThread.swaps (k : onThread (stepPaint R z (Equiv.swap (z i) (z j))) i j w) :
    z w = z i ∨ z w = z j := by
  have h := k.1
  clear k
  induction h with
  | refl => exact .inl rfl
  | tail _ e ih =>
    rw [←e.2]
    rcases ih with p|p
    · exact .inr (by rw [p,Equiv.swap_apply_left])
    exact .inl (by rw [p,Equiv.swap_apply_right])

def fourHeld (r : Fin 5 → S) (z t : S → Hue) (a b c d : Fin 5) :=
  z (r a) = t (r a) ∧ z (r b) = t (r b) ∧ z (r c) = t (r c) ∧ z (r d) = t (r d) ∧
  z (r a) ≠ z (r b) ∧ z (r a) ≠ z (r d) ∧ z (r c) ≠ z (r b) ∧ z (r c) ≠ z (r d)

lemma fourHeld.disagree {a b c d : Fin 5} (h : fourHeld r z t a b c d)
    (q : z i = z (r a) ∨ z i = z (r c)) (p : t i = t (r b) ∨ t i = t (r d)) :
    z i ≠ t i := by
  obtain ⟨_,u,_,v,f,g,l,k⟩ := h
  rw [←u,←v] at p
  rcases q with r|r <;> rcases p with s|s <;> rw [r,s] <;> assumption

end Frontier

end Xinghan.Plane
