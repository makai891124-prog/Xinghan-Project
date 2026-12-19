import BlueSharp
namespace Xinghan.Front
open Finset Blue.Four

abbrev Schedule := Fin 27 → Fin 35 → ℚ
def uses (i : Fin 27) := univ.filter fun k => col k ⊆ row i

def evalRow (i : Fin 27) (w : Fin 35 → ℚ) : ℚ := 1 + ∑ k ∈ uses i, w k

def stable (w : Schedule) (d : ℚ) : Prop :=
  ∀ k i j, k ∈ uses i → k ∈ uses j → |w i k - w j k| ≤ d

def fit (w : Schedule) (e : ℚ) : Prop := ∀ i, |evalRow i (w i)| ≤ e

def offset : Fin 35 → ℤ :=
  ![-271,0,0,0,0,139,53,53,-225,165,0,82,99,35,35,-225,82,82,99,35,35,
    -119,23,40,0,0,-119,40,0,0,-153,17,17,-61,-61]

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem exposed : ∑ i, |sign i| * ((uses i).card:ℤ) = 282 := by decide +kernel

theorem cancel : ∀ k : Fin 35,
    (∑ i, if k ∈ uses i then sign i else 0) = 0 := by decide +kernel

theorem adaptive_table : ∀ i, (282:ℤ) + (∑ k ∈ uses i, (offset k - unit i)) = 0 := by
  decide +kernel

theorem signed (c : Fin 35 → ℚ) : ∑ i, (sign i:ℚ)*evalRow i c = 1 := by
  have hm : ∑ i, (sign i:ℚ) = 1 := by exact_mod_cast total
  simp only [evalRow,mul_add,mul_one,sum_add_distrib,hm,add_eq_left]
  simp only [uses,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have hc : (∑ i, if k ∈ uses i then (sign i:ℚ) else 0) = 0 := by
    exact_mod_cast cancel k
  have u := congrArg (fun x : ℚ => x * c k) hc
  simpa only [sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,uses,mem_filter,mem_univ,true_and] using u

end Xinghan.Front
