import RimProbeTripleRepeat

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def allInk (N : ℕ → Fin 3 → V → Hue) (x : V) (n : ℕ) (c : Hue) :=
  ∀ i j, sameInk N x n c i j

lemma allInk.from_two (a : u₁ ≠ u₂) (b : u₁ ≠ u₃) (t : u₂ ≠ u₃)
    (l : sameInk N x d c₀ u₁ u₂) (r : sameInk N x d c₀ u₂ u₃) :
    allInk N x d c₀ := by
  have v (i : Fin 3) : sameInk N x d c₀ u₁ i := by
    by_cases e : i = u₁
    · subst i
      exact sameInk.refl _ _ _ _ _
    rcases other_three _ _ _ _ a b t e with h|h
    · exact h ▸ l
    exact h ▸ l.trans r
  exact fun i j => (v i).symm.trans (v j)

lemma allInk.mates (a : ∀ i, ∃ j, i ≠ j ∧ sameInk N x d c₀ i j) :
    allInk N x d c₀ := by
  intro i j
  by_cases e : i = j
  · subst j
    exact sameInk.refl _ _ _ _ _
  obtain ⟨k,b,t⟩ := third_track _ _ e
  obtain ⟨v,l,f⟩ := a i
  obtain ⟨w,r,g⟩ := a j
  rcases other_three _ _ _ _ e b t l.symm with y|y
  · exact y ▸ f
  rcases other_three _ _ _ _ (Ne.symm e) t b r.symm with z|z
  · exact (show sameInk N x d c₀ j i from z ▸ g).symm
  subst v
  subst w
  exact f.trans g.symm

lemma allInk.around (a : Injective π) (b : ∀ i, π i ≠ i)
    (e : u₁ ≠ u₂) (l : sameInk N x d c₀ u₁ u₂) (r : sameInk N x d c₀ (π u₁) (π u₂)) :
    allInk N x d c₀ := by
  have w (i j : Fin 3) (v : i ≠ j) (p : π i = j) (m : sameInk N x d c₀ i j)
      (s : sameInk N x d c₀ (π i) (π j)) : allInk N x d c₀ := by
    rw [p] at s
    refine allInk.from_two v ?_ (Ne.symm (b j)) m s
    intro q
    have t : π j = i := q.symm
    obtain ⟨k,f,g⟩ := third_track i j v
    rcases other_three _ _ _ _ f.symm g.symm v (b k) with y|y
    · exact g (a (t.trans y.symm))
    exact f (a (p.trans y.symm))
  rcases three_round a b e with p|p
  · exact w _ _ e p l r
  exact w _ _ e.symm p l.symm r.symm
end Frontier

end Xinghan.Plane
