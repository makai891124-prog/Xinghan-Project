import DualBarrier

namespace Xinghan.CycleExample

private theorem p10079 : 10079 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10079 : small 30000 (30000 - 10079) = {11} := by
  rw [small, show 30000 - 10079 = 11 * 1811 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 1811 by norm_num).primeFactors]
  decide

private theorem p10093 : 10093 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10093 : small 30000 (30000 - 10093) = {17} := by
  rw [small, show 30000 - 10093 = 17 * 1171 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 1171 by norm_num).primeFactors]
  decide

private theorem p10321 : 10321 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10321 : small 30000 (30000 - 10321) = {11} := by
  rw [small, show 30000 - 10321 = 11 * 1789 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 1789 by norm_num).primeFactors]
  decide

private theorem p10399 : 10399 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10399 : small 30000 (30000 - 10399) = {17} := by
  rw [small, show 30000 - 10399 = 17 * 1153 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 1153 by norm_num).primeFactors]
  decide

private theorem p10343 : 10343 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10343 : small 30000 (30000 - 10343) = {11} := by
  rw [small, show 30000 - 10343 = 11 * 1787 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 1787 by norm_num).primeFactors]
  decide

private theorem p10433 : 10433 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10433 : small 30000 (30000 - 10433) = {17} := by
  rw [small, show 30000 - 10433 = 17 * 1151 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 1151 by norm_num).primeFactors]
  decide

private theorem p10357 : 10357 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10357 : small 30000 (30000 - 10357) = {13} := by
  rw [small, show 30000 - 10357 = 13 * 1511 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 1511 by norm_num).primeFactors]
  decide

private theorem p10909 : 10909 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10909 : small 30000 (30000 - 10909) = {17} := by
  rw [small, show 30000 - 10909 = 17 * 1123 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 1123 by norm_num).primeFactors]
  decide

private theorem p10513 : 10513 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10513 : small 30000 (30000 - 10513) = {13} := by
  rw [small, show 30000 - 10513 = 13 * 1499 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 1499 by norm_num).primeFactors]
  decide

private theorem p11351 : 11351 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s11351 : small 30000 (30000 - 11351) = {17} := by
  rw [small, show 30000 - 11351 = 17 * 1097 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 1097 by norm_num).primeFactors]
  decide

private theorem p10739 : 10739 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10739 : small 30000 (30000 - 10739) = {11,17} := by
  rw [small, show 30000 - 10739 = 11 * 17 * 103 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 103 by norm_num).primeFactors]
  decide

private theorem p11113 : 11113 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s11113 : small 30000 (30000 - 11113) = {17,11} := by
  rw [small, show 30000 - 11113 = 11 * 17 * 101 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 101 by norm_num).primeFactors]
  decide

private theorem p14479 : 14479 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s14479 : small 30000 (30000 - 14479) = {11,17} := by
  rw [small, show 30000 - 14479 = 11 * 17 * 83 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 83 by norm_num).primeFactors]
  decide

private theorem p15227 : 15227 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s15227 : small 30000 (30000 - 15227) = {17,11} := by
  rw [small, show 30000 - 15227 = 11 * 17 * 79 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 79 by norm_num).primeFactors]
  decide

private theorem p16349 : 16349 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s16349 : small 30000 (30000 - 16349) = {11,17} := by
  rw [small, show 30000 - 16349 = 11 * 17 * 73 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 73 by norm_num).primeFactors]
  decide

private theorem p10331 : 10331 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s10331 : small 30000 (30000 - 10331) = {17,13} := by
  rw [small, show 30000 - 10331 = 13 * 17 * 89 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 89 by norm_num).primeFactors]
  decide

private theorem p11657 : 11657 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s11657 : small 30000 (30000 - 11657) = {13,17} := by
  rw [small, show 30000 - 11657 = 13 * 17 * 83 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 83 by norm_num).primeFactors]
  decide

private theorem p12541 : 12541 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s12541 : small 30000 (30000 - 12541) = {17,13} := by
  rw [small, show 30000 - 12541 = 13 * 17 * 79 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 79 by norm_num).primeFactors]
  decide

private theorem p15193 : 15193 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s15193 : small 30000 (30000 - 15193) = {13,17} := by
  rw [small, show 30000 - 15193 = 13 * 17 * 67 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 13 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 67 by norm_num).primeFactors]
  decide

private theorem p17471 : 17471 ∈ windows 30000 3 := by
  rw [windows, Finset.mem_filter, Finset.mem_range]
  exact ⟨by decide, by norm_num, by decide, by decide⟩

private theorem s17471 : small 30000 (30000 - 17471) = {17,11} := by
  rw [small, show 30000 - 17471 = 11 * 17 * 67 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (show Nat.Prime 11 by norm_num).primeFactors,
    (show Nat.Prime 17 by norm_num).primeFactors,
    (show Nat.Prime 67 by norm_num).primeFactors]
  decide

def labels : Fin 10 → ℕ := ![11,17,11,17,11,17,13,17,13,17]
def rows (x : Fin 2 × Fin 10) : ℕ :=
  (![![10079,10093,10321,10399,10343,10433,10357,10909,10513,11351],![10739,11113,14479,15227,16349,10331,11657,12541,15193,17471]] : Fin 2 → Fin 10 → ℕ) x.1 x.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem tenCycle : cycleRows 30000 3 10 labels (finRotate 10) rows := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · rintro ⟨k,i⟩
    fin_cases k <;> fin_cases i
    · exact p10079
    · exact p10093
    · exact p10321
    · exact p10399
    · exact p10343
    · exact p10433
    · exact p10357
    · exact p10909
    · exact p10513
    · exact p11351
    · exact p10739
    · exact p11113
    · exact p14479
    · exact p15227
    · exact p16349
    · exact p10331
    · exact p11657
    · exact p12541
    · exact p15193
    · exact p17471
  · intro i
    fin_cases i
    · exact ⟨by decide, by decide, s10079, s10739⟩
    · exact ⟨by decide, by decide, s10093, s11113⟩
    · exact ⟨by decide, by decide, s10321, s14479⟩
    · exact ⟨by decide, by decide, s10399, s15227⟩
    · exact ⟨by decide, by decide, s10343, s16349⟩
    · exact ⟨by decide, by decide, s10433, s10331⟩
    · exact ⟨by decide, by decide, s10357, s11657⟩
    · exact ⟨by decide, by decide, s10909, s12541⟩
    · exact ⟨by decide, by decide, s10513, s15193⟩
    · exact ⟨by decide, by decide, s11351, s17471⟩

theorem excess30000 (w : ℕ →₀ ℚ) (hw : allowed 30000 w) :
    (2 : ℚ) ≤ energy 30000 (activeRows 30000 3) w := by
  exact le_trans (by norm_num) (cycleFloor 30000 3 10 labels (finRotate 10) rows tenCycle w hw)

theorem excluded30000 : ¬certificate 30000 3 :=
  cycleObstruct 30000 3 10 labels (finRotate 10) rows
    (by decide) (by decide) (by decide) tenCycle

end Xinghan.CycleExample

