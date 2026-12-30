import RimProbeSideDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}


omit [Fintype V] in
lemma pairCost.inside (R : V → V → Prop) (S : Finset V) (f : V → Hue) :
    pairCost R S f q0 q1 + pairCost R S f q2 q3 =
      2 * (S.card : ℤ) - ((edgeEnds R S : ℤ) - edgeEnds (crossOnly R (firstMap f)) S) := by
  simp only [pairCost,tax_sites,tax_links,sub_add_sub_comm,← Finset.sum_add_distrib]
  apply congrArg₂ (· - ·)
  · have e : ∀ t, sideTax q0 q1 t + sideTax q2 q3 t = 2 := by decide
    simp only [e,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [edgeEnds,edgeEnds,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cross_ends,←mul_one ((friends R S i).card:ℤ),←nsmul_eq_mul,←Finset.sum_const,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (by decide : ∀ a b : Hue, edgeTax q0 q1 a b + edgeTax q2 q3 a b =
    1 - if a.1 ≠ b.1 then 1 else 0) _ _

theorem FullFan.sides (h : FullFan R x p) (z : MaximalNet R S)
    (l : f ∘ p = lockB) (v : Proper (omitAt R x) f) :
    pairCost R (S.erase x) f q0 q1 + pairCost R (S.erase x) f q2 q3 = 6 := by
  rw [pairCost.inside]
  have a := h.cross_exact z l v
  have b := h.edge_budget z
  omega
end Frontier

end Xinghan.Plane
