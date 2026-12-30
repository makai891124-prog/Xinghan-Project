import RimProbeFieldChoice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin

def dotBudget (d : ℕ) := 4^(d/3) * (d%3+1)

lemma dotBudget.jump (d k : ℕ) (e : 1 ≤ k) (u : k ≤ 4) :
    dotBudget d ≤ dotBudget (d+(k-1)) ∧ dotBudget (d+(k-1)) ≤ k * dotBudget d := by
  by_cases l : d%3+k-1 < 3
  · have a : (d+(k-1))/3 = d/3 := by omega
    have b : (d+(k-1))%3+1 = d%3+k := by omega
    unfold dotBudget
    rw [a,b,mul_left_comm k]
    refine ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ ?_⟩
    rw [mul_add,mul_one]
    have v := Nat.mul_le_mul_right (d%3) e
    omega
  have a : (d+(k-1))/3 = d/3+1 := by omega
  have b : (d+(k-1))%3+1 + 3 = d%3+k := by omega
  unfold dotBudget
  rw [a,pow_succ,mul_assoc,mul_left_comm k]
  refine ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ ?_⟩
  rw [mul_add k,mul_one]
  have f := Nat.mul_le_mul_right (3-d%3) u
  rw [Nat.mul_sub,Nat.mul_sub] at f
  exact by omega

lemma dotBudget.mono : Monotone dotBudget :=
  monotone_nat_of_le_succ (fun i => (dotBudget.jump i 2 (by decide) (by decide)).1)
end Frontier

end Xinghan.Plane
