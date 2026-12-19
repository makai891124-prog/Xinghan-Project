import BlueSharp
namespace Xinghan.Blue.Four
open Finset Parity
variable {N j : ℕ} {x : Fin 8 → ℕ}

theorem local_price (f : Fin 27 → ℚ) (hs : ∑ i, (sign i : ℚ)*f i = 1) :
    2 ≤ ∑ i, 118*|((sign i):ℚ)| * (f i)^2 := by
  have hp : ∑ i, |((sign i):ℚ)| = 59 := by exact_mod_cast expense
  have h (i : Fin 27) :
      4*((sign i : ℚ)*f i) - (2/59)*|((sign i):ℚ)| ≤
        118*|((sign i):ℚ)| * (f i)^2 := by
    have h₁ : |(sign i:ℚ)| * (unit i:ℚ) = sign i := by exact_mod_cast (per_unit i).2.2
    have h₂ : (unit i:ℚ)^2 = 1 := by exact_mod_cast (per_unit i).2.1
    have ht := mul_nonneg (abs_nonneg (sign i:ℚ)) (sq_nonneg (59*f i - (unit i:ℚ)))
    rw [sub_sq,h₂] at ht
    nlinarith only [ht,congrArg (fun z : ℚ => z * f i) h₁]
  have t := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hs,hp] at t
  linarith

def allocation (N j : ℕ) (x : Fin 8 → ℕ) (R : Fin 27 → Finset ℕ) :=
    ∀ i, R i ⊆ samples N j x i ∧ ((R i).card : ℤ) = 118*|sign i|

theorem exact_price {R : Fin 27 → Finset ℕ} (hn : 0 < N) (hf : fits N x)
    (hp : payable N x) (ha : allocation N j x R) :
    IsLeast {e : ℚ | ∃ w, allowed N w ∧ energy N (univ.biUnion R) w = e} 2 := by
  have hd : (↑(univ : Finset (Fin 27)) : Set (Fin 27)).PairwiseDisjoint R := by
    intro i _ k _ h
    refine disjoint_left.mpr fun p hi hk => h ?_
    have he := (mem_filter.mp ((ha i).1 hi)).2.symm.trans (mem_filter.mp ((ha k).1 hk)).2
    apply separated
    exact Subset.antisymm ((image_subset_image_iff hf.1).mp he.le)
      ((image_subset_image_iff hf.1).mp he.ge)
  constructor
  · have hr : represented N j x (univ.biUnion R) := by
      intro p he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact ⟨i,(ha i).1 hi⟩
    obtain ⟨w,hw,he⟩ := counterweight hn hf.1 hp hr
    refine ⟨w,hw,?_⟩
    have hc : ((univ.biUnion R).card:ℤ) = 6962 := by
      rw [card_biUnion hd,Nat.cast_sum,sum_congr rfl (fun i _ => (ha i).2),← mul_sum,expense]
      norm_num
    have hh : ((univ.biUnion R).card:ℚ) = 6962 := by exact_mod_cast hc
    rw [he,hh]
    norm_num
  · rintro e ⟨w,hw,rfl⟩
    obtain ⟨c,hc⟩ := compressRows N _ (activeNZ N j) w hw
    rw [energy,sum_biUnion hd]
    refine (local_price _ (scalar j hf c)).trans ?_
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [← show ((R i).card:ℚ) = 118 * |(sign i:ℚ)| by exact_mod_cast (ha i).2,
      ← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun p he => ?_
    obtain ⟨hv,hl⟩ := mem_filter.mp ((ha i).1 he)
    rw [hc p hv,← hl]
    rfl

end Xinghan.Blue.Four
