import Grid978
namespace Xinghan.Grid974
open Grid978 (total total_eq)

/-- Same integrand as the fine grid in the note, with 50 rather than
20 units per cell. All bounds are outward rounded. -/
def loss (t : ℕ) := 10400*100000*10^18 / (t*(t-5200))+1

def cell (i j : ℕ) : ℕ :=
  if i+j+30720 ≤ 50000 ∨ 2*i ≤ j+50 ∨ 2*j ≤ i+50 then 0
  else
    let a := i+j
    let b := a+100
    let lo := max (6*25200) (max (3*(69280-a)) (6*(69280-2*a)))
    let hi := min (6*30710) (min (4*(69270-b)) (6*69270-9*b))
    let score := (8*(hi-lo)*100000*10^18)/(6*(69280-a-2600)^2) - loss (69270-b)
    score*2500/(2*(i+50)*(j+50))

def row (i j : ℕ) := cell (6400+50*i) (6400+50*j)
def cut (j : ℕ) := loss (69270-(25200+j)-1)/(25200+j)+1
def low := total (fun i => total (row i) 150) 150
def high := total cut 5510

set_option maxHeartbeats 300000000
set_option maxRecDepth 50000
theorem lower : low = 138084529910599483 := by decide +kernel
theorem upper : high = 137893331851784498 := by decide +kernel

theorem bridge :
    (∑ j ∈ Finset.range 5510, cut j) + 191198058814985 =
    ∑ i ∈ Finset.range 150, ∑ j ∈ Finset.range 150, row i j := by
  have a := lower
  have b := upper
  unfold low at a
  unfold high at b
  simp only [total_eq] at a b
  rw [a,b]

theorem radius {R : ℕ → ℝ} (start : R 0 ≤ 1312)
    (step : ∀ i < 11, R (i+1) ≤ R i - 125) : R 11 < 0 := by
  have k (i) (hi : i ≤ 11) : R i ≤ 1312 - 125*(i:ℝ) := by
    induction i with
    | zero => simpa using start
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),step n (by omega)]
  have h := k 11 le_rfl
  norm_num at h
  linarith
end Xinghan.Grid974
