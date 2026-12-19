import FrontTable
namespace Xinghan.Front
open Finset Blue.Four

theorem center {w : Schedule} {d : ℚ} (hs : stable w d) :
    ∃ c : Fin 35 → ℚ, ∀ i, ∀ k ∈ uses i, |c k - w i k| ≤ d/2 := by
  have h (k : Fin 35) : ∃ t : ℚ, ∀ i, k ∈ uses i → |t - w i k| ≤ d/2 := by
    let I := univ.filter fun i => k ∈ uses i
    by_cases e : I.Nonempty
    · obtain ⟨m,hm,hmax⟩ := exists_max_image I (fun i => w i k) e
      refine ⟨w m k - d/2, fun i hi => ?_⟩
      have h₁ := hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      have h₂ := (abs_le.mp (hs k m i (mem_filter.mp hm).2 hi)).2
      rw [abs_le]
      constructor <;> linarith
    · exact ⟨0,fun i hi => (e ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩
  choose c hc using h
  exact ⟨c,fun i k hk => hc k i hk⟩

theorem front_lower {w : Schedule} {d e : ℚ} (hs : stable w d) (hf : fit w e) :
    1 ≤ 59*e + 141*d := by
  obtain ⟨c,hc⟩ := center hs
  have row_bound (i : Fin 27) : |evalRow i c| ≤ e + (uses i).card * (d/2) := by
    have a : evalRow i c = evalRow i (w i) + ∑ k ∈ uses i, (c k - w i k) := by
      rw [evalRow,evalRow,sum_sub_distrib]
      ring
    rw [a]
    apply (abs_add_le _ _).trans
    apply add_le_add (hf i)
    rw [← nsmul_eq_mul,← sum_const]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hc i))
  have h₁ : (∑ i, |(sign i:ℚ)|) = 59 := by exact_mod_cast Blue.Four.expense
  have h₂ : (∑ i, |(sign i:ℚ)| * ((uses i).card:ℚ)) = 282 := by exact_mod_cast exposed
  have h : (∑ i, (sign i:ℚ)*evalRow i c) ≤
      ∑ i, |(sign i:ℚ)| * (e + (uses i).card * (d/2)) := by
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (row_bound i) (abs_nonneg _)
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at h
  rw [signed,h₁,h₂] at h
  linarith

end Xinghan.Front
