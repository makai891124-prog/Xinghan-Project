import RimProbeCrossSum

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

variable [Fintype V]

theorem FullFan.cross_choice (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y)) :
    ¬noFloat R S x p f q0 q2 ∨ ¬noFloat R S x p f q1 q2 ∨
    ¬noFloat R S x p g q0 q3 ∨ ¬noFloat R S x p g q1 q3 := by
  by_contra! bad
  obtain ⟨c₃,c₄,c₅,c₆⟩ := bad
  have a := h.one_root z s c₃.meets (i:=2) (Or.inr rfl) (by unfold Two rimNext;decide)
  have b := h.two_unique z u s c₄.meets (i:=0) (j:=2) (by decide) (by decide) (by decide)
  have c := h.two_unique z r t c₅.meets (i:=1) (j:=4) (by decide) (by decide) (by decide)
  have d := h.one_root z t c₆.meets (i:=4) (Or.inr rfl) (by unfold Two rimNext;decide)
  have w := cross_mix f g R (S.erase x) (off_pair u) (off_pair r) (fun y _ => v y)
  have e := h.cross_bound z s
  omega

theorem FullFan.first_readers (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y))
    (a : readsTwo R x p q f 1) (b : readsTwo R x p q g 0) : False := by
  rcases h.cross_choice z u r s t v with e|e|e|e
  · exact e (h.detect z k u s (by decide) (by unfold watches Two;decide) a)
  · exact e (h.detect z k u s (by decide) (by unfold watches Two;decide) a)
  · exact e (h.detect z k r t (by decide) (by unfold watches Two;decide) b)
  exact e (h.detect z k r t (by decide) (by unfold watches Two;decide) b)

end Frontier

end Xinghan.Plane
