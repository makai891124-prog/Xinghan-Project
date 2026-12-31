import RimProbeApartKeep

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

lemma heldTail.separate (e : heldTail r z t) (l : rimLocked R r z) (k : rimLocked R r t) :
    fourHeld r z t 1 2 3 4 := by
  have f {i j : Fin 5} (d : z (r i) = z (r j)) (g : i ≠ 0) (t : j ≠ 0) :=
    e.distinct l.all_read k.all_read g t d
  refine ⟨e.2 _ (by decide),e.2 _ (by decide),e.2 _ (by decide),e.2 _ (by decide),
    ?_,?_,?_,?_⟩
  all_goals
    intro d
    have eq := f d (by decide) (by decide)
    omega

lemma heldTail.doubled (e : heldTail r z t)
    (l : rimLocked R r z) (k : rimLocked R r t) (c : rimCycleOK (z ∘ r)) :
    z (r 0) = z (r 2) ∨ z (r 0) = z (r 3) := by
  obtain ⟨i,b⟩ := e.full l.all_read k.all_read (z (r 0))
  have a : z (r 0) ≠ z (r 1) := c 0
  have d : z (r 4) ≠ z (r 0) := c 4
  have m : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases m with rfl|rfl|rfl|rfl
  · exact False.elim (a b.symm)
  · exact .inl b.symm
  · exact .inr b.symm
  exact False.elim (d b)

lemma heldTail.solo {i : Fin 5} (e : heldTail r z t) (l : rimLocked R r z)
    (k : rimLocked R r t) (a : i ≠ 0) (b : z (r 0) ≠ z (r i)) : rimAlone r z i := by
  intro j h
  by_cases f : j = 0
  · subst j
    exact False.elim (b h)
  exact e.distinct l.all_read k.all_read f a h

end Frontier

end Xinghan.Plane
