import RimProbeCrossCap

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

lemma four_marks : ∀ a a' : Hue, keepsLast a a' →
    sideTax q0 q2 a + sideTax q1 q2 a + sideTax q0 q3 a' + sideTax q1 q3 a' = 4 := by
  unfold keepsLast
  decide

lemma four_links : ∀ a b a' b' : Hue, a ≠ b → a' ≠ b' →
    keepsLast a a' → keepsLast b b' →
    edgeTax q0 q2 a b + edgeTax q1 q2 a b + edgeTax q0 q3 a' b' + edgeTax q1 q3 a' b' =
      if a.1 ≠ b.1 then 1 else 0 := by
  unfold keepsLast
  decide

lemma cross_ends (S : Finset V) (R : V → V → Prop) (f : V → Hue) (i : V) :
    ((friends (crossOnly R (firstMap f)) S i).card:ℤ) =
    ∑ j ∈ friends R S i, if (f i).1 ≠ (f j).1 then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext j
  simp only [friend_mem,crossOnly,firstMap,Finset.mem_filter,and_assoc]

end Frontier

end Xinghan.Plane
