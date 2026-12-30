import RimProbeLoadSite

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

def keepsLast (t u : Hue) := (t = q2 ↔ u = q2) ∧ (t = q3 ↔ u = q3)


lemma six_marks : ∀ a a' : Hue, keepsLast a a' →
    sideTax q0 q1 a + sideTax q2 q3 a + sideTax q0 q2 a + sideTax q1 q2 a +
    sideTax q0 q3 a' + sideTax q1 q3 a' = 6 := by unfold keepsLast; decide

lemma six_links : ∀ a b a' b' : Hue, a ≠ b → a' ≠ b' →
    keepsLast a a' → keepsLast b b' →
    edgeTax q0 q1 a b + edgeTax q2 q3 a b + edgeTax q0 q2 a b + edgeTax q1 q2 a b +
    edgeTax q0 q3 a' b' + edgeTax q1 q3 a' b' = 1 := by unfold keepsLast; decide

end Frontier

end Xinghan.Plane
