import RimProbeApartWalk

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

/-- If the moving rim site switches towards position 3, exchange
    the two records before applying this lemma. -/
lemma heldTail.sides (e : heldTail r z t) (l : rimLocked R r z) (k : rimLocked R r t)
    (c : rimCycleOK (z ∘ r)) (d : rimCycleOK (t ∘ r))
    (u : z (r 0) = z (r 2)) :
    t (r 0) = t (r 3) ∧ rimAlone r z 1 ∧ rimAlone r z 3 ∧
    rimAlone r t 2 ∧ rimAlone r t 4 := by
  have q : t (r 0) ≠ t (r 2) :=
    fun j => e.1 (u.trans ((e.2 _ (by decide)).trans j.symm))
  have b : t (r 0) = t (r 3) := (e.mirror.doubled k l d).resolve_left q
  have g : z (r 0) ≠ z (r 3) :=
    fun j => e.1 (j.trans ((e.2 _ (by decide)).trans b.symm))
  exact ⟨b,e.solo l k (by decide) (c 0),e.solo l k (by decide) g,
    e.mirror.solo k l (by decide) q,e.mirror.solo k l (by decide) (Ne.symm (d 4))⟩

lemma heldTail.off_rim (e : heldTail r z t) (u : z (r 0) = z (r 2))
    (h : fourHeld r z t 1 2 3 4) (b : w ∈ edits z t)
    (g : z w = z (r 1) ∨ z w = z (r 3)) : ∀ i, w ≠ r i := by
  intro i d
  subst w
  by_cases k : i = 0
  · subst i
    rw [u] at g
    exact g.elim (Ne.symm h.2.2.2.2.1) (Ne.symm h.2.2.2.2.2.2.1)
  exact (edits.mem.mp b) (e.2 _ k)

end Frontier

end Xinghan.Plane
