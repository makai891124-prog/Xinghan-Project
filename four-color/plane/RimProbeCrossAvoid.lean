import RimProbeCrossFree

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

theorem FullFan.avoid_first (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y)) :
    (∃ i, i ≠ 0 ∧ oneAway (holes R x) p (afterJoint q) x f i) ∨
    (∃ i, i ≠ 0 ∧ oneAway (holes R x) p (afterJoint q) x g i) := by
  rcases h.cross_choice z u r s t v with e|e|e|e
  · exact .inl ⟨4,by decide,h.free_site z k u s (by decide) e (by unfold shield Two;decide)⟩
  · exact .inl ⟨3,by decide,h.free_site z k u s (by decide) e (by unfold shield Two;decide)⟩
  · exact .inr ⟨2,by decide,h.free_site z k r t (by decide) e (by unfold shield Two;decide)⟩
  exact .inr ⟨1,by decide,h.free_site z k r t (by decide) e (by unfold shield Two;decide)⟩

end Frontier

end Xinghan.Plane
