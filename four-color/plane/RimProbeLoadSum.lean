import RimProbeLoadMix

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

theorem pair_mix (f g : V → Hue) (R : V → V → Prop) (S : Finset V)
    (a : ∀ i ∈ S, ∀ j ∈ S, R i j → f i ≠ f j)
    (b : ∀ i ∈ S, ∀ j ∈ S, R i j → g i ≠ g j)
    (t : ∀ i ∈ S, keepsLast (f i) (g i)) :
    pairCost R S f q0 q1 + pairCost R S f q2 q3 + pairCost R S f q0 q2 +
    pairCost R S f q1 q2 + pairCost R S g q0 q3 + pairCost R S g q1 q3 =
    6 * (S.card:ℤ) - edgeEnds R S := by
  simp only [pairCost,tax_sites,tax_links,sub_add_sub_comm,← Finset.sum_add_distrib]
  apply congrArg₂ (· - ·)
  · calc
      _ = ∑ _i ∈ S, (6:ℤ) := Finset.sum_congr rfl (fun i d => six_marks _ _ (t i d))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [edgeEnds,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i d
  calc
    _ = ∑ _j ∈ friends R S i, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro j s
      obtain ⟨e,h⟩ := friend_mem.mp s
      exact six_links _ _ _ _ (a i d j e h) (b i d j e h) (t i d) (t j e)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]

end Frontier

end Xinghan.Plane
