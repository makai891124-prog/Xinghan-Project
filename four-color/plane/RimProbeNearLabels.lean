import RimProbeNearTransfer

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

theorem FiveViews.step_bits (h : FiveViews E p y T) (a : f ∈ orbitRows T p y s β)
    (r : g ∈ T) (t : g ∘ ringShift p s = stepWord) (v : ∀ y, keepsLast (f y) (g y)) :
    backName ∘ g ∈ orbitRows T p y (s+2) (oppositeBits β) := by
  obtain ⟨_,_,b⟩ := orbit_mem.mp a
  have w (j) : g (p (s+j)) = stepWord j := congrFun t j
  refine orbit_mem.mpr ⟨(h.sealed s).rename _ _ r,fun j => ?_,fun j => ?_⟩
  · rw [comp_apply,add_assoc,w]
    exact backName_turn _
  rw [comp_apply,add_assoc]
  have c := h.proper g r (s+(2+j))
  rw [w,add_assoc,w] at c
  have d := v (y (s+(2+j)))
  rw [b] at d
  exact step_bit j _ _ c.1 c.2 d

def nearby (T : Tables V) (p y : Fin 5 → V) (x : V) (β : Fin 5 → Bool) (i : Fin 5) :=
  ∃ s f, f ∈ orbitRows T p y s β ∧ oneAway T p y x f i

end Frontier

end Xinghan.Plane
