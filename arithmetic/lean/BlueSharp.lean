import BlueGap

namespace Xinghan.Blue.Four
open Finset Parity

/-- Prices multiplied by 59. The singleton prices by band are
-56,-46,-32,-14. The off-diagonal band prices are 43,28,12,20,8,4.
There is no use of the two most expensive axes together. -/
def col : Fin 35 → Finset (Fin 8) :=
  ![{0},
    {0,1},
    {0,2},
    {0,3},
    {0,4},
    {0,5},
    {0,6},
    {0,7},
    {1},
    {1,2},
    {1,3},
    {1,4},
    {1,5},
    {1,6},
    {1,7},
    {2},
    {2,3},
    {2,4},
    {2,5},
    {2,6},
    {2,7},
    {3},
    {3,4},
    {3,5},
    {3,6},
    {3,7},
    {4},
    {4,5},
    {4,6},
    {4,7},
    {5},
    {5,6},
    {5,7},
    {6},
    {7}]

def price : Fin 35 → ℤ :=
  ![-56,43,43,28,28,28,12,12,-46,32,20,20,20,8,8,-46,20,20,20,8,8,-32,12,12,4,4,-32,12,4,4,-32,4,4,-14,-14]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem price_table : ∀ i,
    (59:ℤ) + (∑ k, if col k ⊆ row i then price k else 0) = unit i := by
  decide +kernel

def payable (N : ℕ) (x : Fin 8 → ℕ) : Prop :=
  ∀ k, ((col k).image x).Nonempty ∧
    (∀ p ∈ (col k).image x, Nat.Prime p ∧ p^3 ≤ N) ∧
    (∏ p ∈ (col k).image x,p)^2 ≤ N

variable {N j : ℕ} {x : Fin 8 → ℕ} {T : Finset ℕ}

theorem trial (j : ℕ) (hn : 0 < N) (hx : Function.Injective x) (hpay : payable N x) :
    ∃ w, allowed N w ∧ ∀ i, ∀ p ∈ samples N j x i, residual N w p = (unit i:ℚ)/59 := by
  let U := fun k => (col k).image x
  let S := univ.image U
  let c := fun B => ∑ k, if U k = B then -(price k:ℚ)/59 else 0
  obtain ⟨w,h1,hw,he⟩ := realizeWeights N S c hn (by
    intro B hB
    obtain ⟨k,_,rfl⟩ := mem_image.mp hB
    exact hpay k)
  refine ⟨w,⟨h1,hw⟩,fun i p hp => ?_⟩
  obtain ⟨ha,hl⟩ := mem_filter.mp hp
  change small N (N-p) = _ at hl
  rw [residual,he _ (activeNZ _ _ _ ha),hl]
  have hs : (∑ B ∈ S.filter (fun B => B ⊆ (row i).image x), c B) =
      -((∑ k, if col k ⊆ row i then price k else 0:ℤ):ℚ)/59 := by
    unfold c
    rw [sum_comm,Int.cast_sum,← sum_neg_distrib,sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite_eq]
    have hh : U k ∈ S := mem_image_of_mem U (mem_univ k)
    have hi : U k ⊆ (row i).image x ↔ col k ⊆ row i := image_subset_image_iff hx
    simp only [mem_filter,hh,true_and,hi]
    split <;> simp
  rw [hs,← price_table i,Int.cast_add]
  push_cast
  ring

def represented (N j : ℕ) (x : Fin 8 → ℕ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, ∃ i, p ∈ samples N j x i

theorem counterweight (hn : 0 < N) (hx : Function.Injective x) (hpay : payable N x)
    (hr : represented N j x T) :
    ∃ w, allowed N w ∧ energy N T w = (T.card:ℚ)/3481 := by
  obtain ⟨w,hw,he⟩ := trial j hn hx hpay
  refine ⟨w,hw,?_⟩
  have h (p : ℕ) (hp : p ∈ T) : (residual N w p)^2 = 1/3481 := by
    obtain ⟨i,hi⟩ := hr p hp
    have hsq : (unit i:ℚ)^2 = 1 := by exact_mod_cast (per_unit i).2.1
    rw [he i p hi,div_pow,hsq]
    norm_num
  change (∑ p ∈ T, (residual N w p)^2) = _
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  ring

/-- A threshold certificate confined to these 27 labels needs at least
6962 actual rows, even when arbitrary rational weights are available. -/
theorem minimum_rows (hn : 0 < N) (hx : Function.Injective x) (hpay : payable N x)
    (hr : represented N j x T) (h : ∀ w, allowed N w → 2 ≤ energy N T w) :
    6962 ≤ T.card := by
  obtain ⟨w,hw,he⟩ := counterweight hn hx hpay hr
  have u := h w hw
  rw [he] at u
  exact_mod_cast (show (6962:ℚ) ≤ T.card by linarith)

end Xinghan.Blue.Four
