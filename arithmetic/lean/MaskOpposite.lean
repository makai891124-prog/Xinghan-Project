import MaskParity

namespace Xinghan.MaskAP
open Finset

/-- Transfer a lower bound on the total mandatory mass on pairs and triples
into a weight-independent deficit of prime cofactors on triple columns. -/
theorem opposite {ι : Type*} [DecidableEq ι] (U V J : Finset ι)
    (g s r p err : ι → ℝ) (H E ε : ℝ)
    (hv : V ⊆ J) (hε : 0 ≤ ε) (h1 : ε ≤ 1)
    (hs : ∀ i ∈ U, 0 ≤ s i)
    (he : ∀ i ∈ U ∪ V, 0 ≤ err i)
    (hl : ∀ i ∈ U, g i ≤ s i + err i)
    (hr : ∀ i ∈ V, g i ≤ r i + err i)
    (hm : H ≤ (∑ i ∈ U, g i) + ∑ i ∈ V, g i)
    (hc : (∑ i ∈ U, s i) + ∑ i ∈ V, p i ≤ E) :
    ε * H - 2 * E - (∑ i ∈ U, err i) - (∑ i ∈ V, err i) ≤
      ∑ i ∈ J, max 0 (ε * r i - 2 * p i) := by
  have hu := sum_le_sum hl
  have hw := sum_le_sum hr
  rw [sum_add_distrib] at hu hw
  have hbound := hm.trans (add_le_add hu hw)
  have hs' := sum_nonneg hs
  have hU := sum_nonneg (s:=U) (f:=err) (fun i hi => he i (mem_union_left V hi))
  have hV := sum_nonneg (s:=V) (f:=err) (fun i hi => he i (mem_union_right U hi))
  calc
    _ ≤ ∑ i ∈ V, (ε * r i - 2 * p i) := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum]
      linarith only [hc, mul_le_mul_of_nonneg_left hbound hε,
        mul_le_mul_of_nonneg_right (h1.trans (by norm_num : (1:ℝ) ≤ 2)) hs',
        mul_le_mul_of_nonneg_right h1 hU,mul_le_mul_of_nonneg_right h1 hV]
    _ ≤ ∑ i ∈ V, max 0 (ε * r i - 2 * p i) :=
      sum_le_sum (fun _ _ => le_max_right _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => le_max_left _ _)

/-- Only columns with a very small prime fraction can pay a positive deficit. -/
theorem selected_mass {ι : Type*} (J : Finset ι) (r p : ι → ℝ)
    (ε : ℝ) (hp : ∀ i ∈ J, 0 ≤ p i) :
    ∑ i ∈ J, max 0 (ε * r i - 2 * p i) ≤
      ε * ∑ i ∈ J.filter (fun i => 2 * p i < ε * r i), r i := by
  rw [mul_sum,sum_filter]
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i h
    exact max_le (by linarith only [h,hp i hi]) (by linarith only [hp i hi])
  · rename_i h
    exact max_le le_rfl (by linarith only [h])

end Xinghan.MaskAP
