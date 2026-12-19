import Barrier

namespace Xinghan


theorem s14629 : small 22028 (22028 - 14629) = {7} := by
  rw [small, show 22028 - 14629 = 7 * 7 * 151 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 7 by norm_num).primeFactors,
    (show Nat.Prime 151 by norm_num).primeFactors]
  decide

theorem s13219 : small 22028 (22028 - 13219) = {23} := by
  rw [small, show 22028 - 13219 = 23 * 383 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 23 by norm_num).primeFactors,
    (show Nat.Prime 383 by norm_num).primeFactors]
  decide

theorem s14461 : small 22028 (22028 - 14461) = {7, 23} := by
  rw [small, show 22028 - 14461 = 7 * 23 * 47 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 7 by norm_num).primeFactors,
    (show Nat.Prime 23 by norm_num).primeFactors,
    (show Nat.Prime 47 by norm_num).primeFactors]
  decide

theorem s13921 : small 22028 (22028 - 13921) = {11} := by
  rw [small, show 22028 - 13921 = 11 * 11 * 67 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 67 by norm_num).primeFactors]
  decide

theorem s13681 : small 22028 (22028 - 13681) = {17} := by
  rw [small, show 22028 - 13681 = 17 * 491 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 491 by norm_num).primeFactors]
  decide

theorem s8377 : small 22028 (22028 - 8377) = {11, 17} := by
  rw [small, show 22028 - 8377 = 11 * 17 * 73 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 73 by norm_num).primeFactors]
  decide

theorem s12799 : small 22028 (22028 - 12799) = {11} := by
  rw [small, show 22028 - 12799 = 11 * 839 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 839 by norm_num).primeFactors]
  decide

theorem s14029 : small 22028 (22028 - 14029) = {19} := by
  rw [small, show 22028 - 14029 = 19 * 421 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 19 by norm_num).primeFactors,
    (show Nat.Prime 421 by norm_num).primeFactors]
  decide

theorem s9697 : small 22028 (22028 - 9697) = {11, 19} := by
  rw [small, show 22028 - 9697 = 11 * 19 * 59 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 19 by norm_num).primeFactors,
    (show Nat.Prime 59 by norm_num).primeFactors]
  decide

theorem s12601 : small 22028 (22028 - 12601) = {11} := by
  rw [small, show 22028 - 12601 = 11 * 857 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 857 by norm_num).primeFactors]
  decide

theorem s12391 : small 22028 (22028 - 12391) = {23} := by
  rw [small, show 22028 - 12391 = 23 * 419 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 23 by norm_num).primeFactors,
    (show Nat.Prime 419 by norm_num).primeFactors]
  decide

theorem s11149 : small 22028 (22028 - 11149) = {11, 23} := by
  rw [small, show 22028 - 11149 = 11 * 23 * 43 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 23 by norm_num).primeFactors,
    (show Nat.Prime 43 by norm_num).primeFactors]
  decide

theorem s13669 : small 22028 (22028 - 13669) = {13} := by
  rw [small, show 22028 - 13669 = 13 * 643 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 643 by norm_num).primeFactors]
  decide

theorem s13477 : small 22028 (22028 - 13477) = {17} := by
  rw [small, show 22028 - 13477 = 17 * 503 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 503 by norm_num).primeFactors]
  decide

theorem s12967 : small 22028 (22028 - 12967) = {13, 17} := by
  rw [small, show 22028 - 12967 = 13 * 17 * 41 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 41 by norm_num).primeFactors]
  decide

theorem s12577 : small 22028 (22028 - 12577) = {13} := by
  rw [small, show 22028 - 12577 = 13 * 727 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 727 by norm_num).primeFactors]
  decide

theorem s13687 : small 22028 (22028 - 13687) = {19} := by
  rw [small, show 22028 - 13687 = 19 * 439 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 19 by norm_num).primeFactors,
    (show Nat.Prime 439 by norm_num).primeFactors]
  decide

theorem s12889 : small 22028 (22028 - 12889) = {13, 19} := by
  rw [small, show 22028 - 12889 = 13 * 19 * 37 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 19 by norm_num).primeFactors,
    (show Nat.Prime 37 by norm_num).primeFactors]
  decide


private theorem p14629 : 14629 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13921 : 13921 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12799 : 12799 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12601 : 12601 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13669 : 13669 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12577 : 12577 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13219 : 13219 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13681 : 13681 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p14029 : 14029 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12391 : 12391 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13477 : 13477 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p13687 : 13687 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p14461 : 14461 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p8377 : 8377 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p9697 : 9697 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p11149 : 11149 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12967 : 12967 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem p12889 : 12889 ∈ windows 22028 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private def a0 : Fin 6 → ℕ := ![7,11,11,11,13,13]
private def b0 : Fin 6 → ℕ := ![23,17,19,23,17,19]
private def f0 (x : Fin 3 × Fin 6) : ℕ :=
  (![![14629,13921,12799,12601,13669,12577],![13219,13681,14029,12391,13477,13687],![14461,8377,9697,11149,12967,12889]] : Fin 3 → Fin 6 → ℕ) x.1 x.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem rows22028 : sixRows 22028 3 a0 b0 f0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · rintro ⟨k,i⟩
    fin_cases k <;> fin_cases i
    · exact p14629
    · exact p13921
    · exact p12799
    · exact p12601
    · exact p13669
    · exact p12577
    · exact p13219
    · exact p13681
    · exact p14029
    · exact p12391
    · exact p13477
    · exact p13687
    · exact p14461
    · exact p8377
    · exact p9697
    · exact p11149
    · exact p12967
    · exact p12889
  · intro i
    fin_cases i
    · exact ⟨by decide, by decide, s14629, s13219, s14461⟩
    · exact ⟨by decide, by decide, s13921, s13681, s8377⟩
    · exact ⟨by decide, by decide, s12799, s14029, s9697⟩
    · exact ⟨by decide, by decide, s12601, s12391, s11149⟩
    · exact ⟨by decide, by decide, s13669, s13477, s12967⟩
    · exact ⟨by decide, by decide, s12577, s13687, s12889⟩

theorem excess22028 (w : ℕ →₀ ℚ) (hw : allowed 22028 w) :
    (((windows 22028 3).filter (fun p => small 22028 (22028-p) = ∅)).card : ℚ) + 2 ≤
      energy 22028 (windows 22028 3) w :=
  sixFloor 22028 3 a0 b0 f0 rows22028 w hw

theorem excluded22028 : ¬certificate 22028 3 :=
  sixObstruct 22028 3 a0 b0 f0 (by decide) (by decide) rows22028

theorem budgetFails22028 : ¬affordable 22028 (windows 22028 3) := by
  intro h
  obtain ⟨w,hw,_,he,_⟩ := affordable_exact 22028 (windows 22028 3) (by decide)
    (fun _ hp => Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)) h
  have hall := excess22028 w hw
  rw [he] at hall
  exact (not_le.mpr (lt_add_of_pos_right _ (by norm_num : (0:ℚ)<2))) hall

end Xinghan
