import RimProbeApartHall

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

def heldTail (r : Fin 5 → S) (z t : S → Hue) :=
  z (r 0) ≠ t (r 0) ∧ ∀ j, j ≠ 0 → z (r j) = t (r j)

lemma heldTail.mirror (e : heldTail r z t) : heldTail r t z :=
  ⟨e.1.symm,fun j a => (e.2 j a).symm⟩

lemma tailIndex (i : Fin 5) (a : i ≠ 0) : ∃ j : Fin 4, j.succ = i := by
  refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
  change i.val - 1 + 1 = i.val
  omega

lemma heldTail.full (e : heldTail r z t)
    (h : Surjective (z ∘ r)) (k : Surjective (t ∘ r)) :
    Surjective (fun i : Fin 4 => z (r i.succ)) := by
  intro a
  obtain ⟨i,u⟩ := h a
  by_cases p : i = 0
  · subst i
    obtain ⟨j,w⟩ := k a
    have n : j ≠ 0 := by
      rintro rfl
      exact e.1 (u.trans w.symm)
    obtain ⟨m,rfl⟩ := tailIndex _ n
    exact ⟨m,(e.2 _ n).trans w⟩
  obtain ⟨m,rfl⟩ := tailIndex _ p
  exact ⟨m,u⟩

lemma heldTail.distinct (e : heldTail r z t) (h : Surjective (z ∘ r))
    (k : Surjective (t ∘ r)) {i j : Fin 5} (a : i ≠ 0) (b : j ≠ 0)
    (d : z (r i) = z (r j)) : i = j := by
  have q : Bijective (fun i : Fin 4 => z (r i.succ)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨e.full h k,by rw [Fintype.card_fin,hueSize]⟩
  obtain ⟨f,rfl⟩ := tailIndex _ a
  obtain ⟨g,rfl⟩ := tailIndex _ b
  have w : f = g := q.1 d
  exact congrArg Fin.succ w
