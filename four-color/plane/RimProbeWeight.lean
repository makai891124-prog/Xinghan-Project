import RimProbeBuildTen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

/-- Charge sixty units per unit of excess above degree six.
    We use integral thresholds, with the share capped at sixty. -/
def shareAt (k : ℕ) : ℕ :=
  if k ≤ 6 then 0 else if k = 7 then 20 else if k = 8 then 30 else
  if k = 9 then 45 else if k = 10 then 48 else 60

lemma share_cap {h k : ℕ} (s : 2 * h ≤ k) : h * shareAt k ≤ 60 * (k - 6) := by
  unfold shareAt
  split_ifs <;> omega

def neighbourSum (R : V → V → Prop) (S : Finset V) (x : V) :=
  ∑ i ∈ friends R S x, shareAt (friends R S i).card

lemma cross_weight (hr : Neighbours R) (S K : Finset V) (w : V → ℕ) :
    (∑ i ∈ K, ∑ j ∈ friends R S i, w j) =
    ∑ j ∈ S, (friends R K j).card * w j := by
  simp only [friends,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←smul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ => if_congr
    ⟨hr.back _ _,hr.back _ _⟩ rfl rfl)

lemma weighted_bound (z : CriticalNet R S) (e : K ⊆ degreeFive R S)
    (a : ApartWithin R K) :
    720 + (∑ i ∈ K, neighbourSum R S i) ≤ 60 * (degreeFive R S).card := by
  have t := Finset.sum_le_sum (s:=S)
    (fun i _ => share_cap (half_neighbours z e a i))
  rw [←Finset.mul_sum] at t
  unfold neighbourSum
  rw [cross_weight z.simple S K (fun j => shareAt (friends R S j).card)]
  have d := twelve_sites z
  omega

end Frontier

end Xinghan.Plane
