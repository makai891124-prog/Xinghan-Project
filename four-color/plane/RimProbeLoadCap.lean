import RimProbeLoadSum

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

lemma off_pair (u : f ∈ holes R x) : ∀ i ∈ S.erase x, ∀ j ∈ S.erase x, R i j → f i ≠ f j :=
  fun _ i _ j r => (rim_rows.mp u) ⟨(Finset.mem_erase.mp i).1,(Finset.mem_erase.mp j).1,r⟩

theorem FullFan.seven_short (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (r : g ∈ holes R x) (t : ∀ v, keepsLast (f v) (g v))
    (a : pairCost R (S.erase x) f q0 q1 ≤ 4)
    (b : pairCost R (S.erase x) f q2 q3 ≤ 2)
    (c : pairCost R (S.erase x) f q0 q2 ≤ 2)
    (d : pairCost R (S.erase x) f q1 q2 ≤ 2)
    (e : pairCost R (S.erase x) g q0 q3 ≤ 2)
    (l : pairCost R (S.erase x) g q1 q3 ≤ 2) : False := by
  have k := h.edge_cap z
  have w := pair_mix f g R (S.erase x) (off_pair u) (off_pair r) (fun v _ => t v)
  omega

end Frontier

end Xinghan.Plane
