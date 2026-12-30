import RimProbeLoadNear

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

def stepWord := five_vals q1 q0 q2 q1 q3

theorem FullFan.first_two (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = lockB) (e : rimMeets R S x p f q0 q1) :
    pairCost R (S.erase x) f q0 q1 ≤ 4 := by
  have b : heldBy R S x f q0 q1 {p 1,p 3} := by
    intro D s g
    obtain ⟨j,y⟩ := e D s g
    have d : Two (f ∘ p) q0 q1 j := s.inside y
    rw [t] at d
    have w : ∀ j, Two lockB q0 q1 j → (j = 1 ∨ rimNext j 1) ∨ j = 3 := by
      unfold Two rimNext
      decide
    rcases w j d with l|rfl
    · exact ⟨p 1,Finset.mem_insert_self _ _, h.root_step z t s y (Or.inl rfl) l⟩
    exact ⟨p 3,by simp,y⟩
  have c := pair_bound_by z b
  have t : ({p 1,p 3} : Finset V).card ≤ 2 := by
    simpa using Finset.card_insert_le (p 1) ({p 3} : Finset V)
  omega

variable [Fintype V]

theorem FullFan.six_obstruction (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y))
    (c₁ : rimMeets R S x p f q0 q1)
    (c₂ : rimMeets R S x p f q2 q3)
    (c₃ : rimMeets R S x p f q0 q2)
    (c₄ : rimMeets R S x p f q1 q2)
    (c₅ : rimMeets R S x p g q0 q3)
    (c₆ : rimMeets R S x p g q1 q3) : False := by
  apply h.seven_short z u r v (h.first_two z s c₁)
  · exact h.two_unique z u s c₂ (i:=2) (j:=4) (by decide) (by decide) (by decide)
  · exact h.one_root z s c₃ (i:=2) (Or.inr rfl) (by unfold Two rimNext;decide)
  · exact h.two_unique z u s c₄ (i:=0) (j:=2) (by decide) (by decide) (by decide)
  · exact h.two_unique z r t c₅ (i:=1) (j:=4) (by decide) (by decide) (by decide)
  exact h.one_root z t c₆ (i:=4) (Or.inr rfl) (by unfold Two rimNext;decide)

end Frontier

end Xinghan.Plane
