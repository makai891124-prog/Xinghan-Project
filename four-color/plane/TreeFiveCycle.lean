import TreeThreeSeam

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


def nxt (i : Fin 5) := i+1

lemma nxt_cycle (i : Fin 5) : nxt (nxt (nxt (nxt (nxt i)))) = i := by
  unfold nxt
  rw [add_assoc,add_assoc,add_assoc,add_assoc]
  exact add_zero i

lemma around_five (i j : Fin 5) : j = i ∨ j = nxt i ∨ j = nxt (nxt i) ∨
    j = nxt (nxt (nxt i)) ∨ j = nxt (nxt (nxt (nxt i))) := by
  have v : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have e : j = i + (j-i) := by abel
  unfold nxt
  simp only [add_assoc]
  rcases v (j-i) with h|h|h|h|h <;> rw [h] at e
  · exact Or.inl (by simpa using e)
  · exact Or.inr (.inl e)
  · exact Or.inr (.inr (.inl e))
  · exact Or.inr (.inr (.inr (.inl e)))
  exact Or.inr (.inr (.inr (.inr e)))

def Circulates (aa bb : Fin 5 → Prop) :=
  ∀ i, (aa (nxt i) ∨ bb i) ↔ (aa i ∨ bb (nxt (nxt i)))

def FiveCaps (aa bb : Fin 5 → Prop) :=
  ∀ i, aa i ∨ bb i ∨ bb (nxt i) ∨ bb (nxt (nxt (nxt i)))

def Spread (bb : Fin 5 → Prop) :=
  ∀ i, bb i ∨ bb (nxt i) ∨ bb (nxt (nxt (nxt i)))

lemma fill_cycle (h : Circulates aa bb) (i : Fin 5)
    (a : aa i) (x : ¬bb i) (y : ¬bb (nxt i)) : ∀ j, aa j := by
  have t := ((h i).mpr (.inl a)).resolve_right x
  have u := ((h (nxt i)).mpr (.inl t)).resolve_right y
  have v := h (nxt (nxt (nxt (nxt i))))
  have w := h (nxt (nxt (nxt i)))
  simp only [nxt_cycle] at v w
  have r := (v.mp (.inl a)).resolve_right y
  have s := (w.mp (.inl r)).resolve_right x
  intro j
  rcases around_five i j with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact t
  · exact u
  · exact s
  exact r

lemma cycle_or_spread (h : Circulates aa bb) (c : FiveCaps aa bb)
    (v : ¬ (∀ i, aa i)) : Spread bb := by
  intro i
  rcases c i with a|r
  · by_cases x : bb i
    · exact .inl x
    by_cases y : bb (nxt i)
    · exact .inr (.inl y)
    exact False.elim (v (fill_cycle h i a x y))
  exact r

end Canopy

end Xinghan.Plane
