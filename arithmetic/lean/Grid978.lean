import Mathlib

namespace Xinghan.Grid978

def up (t : ℕ) : ℕ := 880 * 10000 * 10^18 / ((t-220)*(t-440)) + 1
def beta (i : ℕ) : ℕ :=
  (8*(3*(3113-i-5)-(6888-i))*10000*10^18)/(3*(6888-i-220)^2) - up (6887-i-5)

def score (i j : ℕ) : ℕ :=
  if i+j+3112 ≤ 5000 ∨ 2*i ≤ j+5 ∨ 2*j ≤ i+5 then 0
  else
    let a := i+j
    let b := i+j+10
    let lo := max (6*2550) (max (3*(6888-a)) (6*(6888-2*a)))
    let hi := min (6*3110) (min (4*(6887-b)) (6*6887-9*b))
    let coeff := (8*(hi-lo)*10000*10^18)/(6*(6888-a-220)^2) - up (6887-b)
    coeff*25/(2*(i+5)*(j+5))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def bottom (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => min (bottom f n) (f (n+1))

def lower : ℕ := total (fun i => total (fun j =>
    score (600+5*i) (600+5*j)) 150) 150
def upper : ℕ := total (fun j => up (6887-(2550+j)-1)/(2550+j)+1) 560
def least : ℕ := bottom (fun i => beta (600+5*i)) 85

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

theorem min_le (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : bottom f n ≤ f i := by
  induction n with
  | zero => simp [show i = 0 by omega, bottom]
  | succ n ih =>
    rw [bottom]
    obtain h|h := Nat.eq_or_lt_of_le h
    · exact h.symm ▸ min_le_right _ _
    exact (min_le_left _ _).trans (ih (by omega))

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000

theorem min_value : least = 35060127513773857 := by decide +kernel
theorem upper_value : upper = 126026874188099641 := by decide +kernel
theorem lower_value : lower = 129659269706138284 := by decide +kernel

theorem all_pos (i : ℕ) (h : i < 86) :
    35060000000000000 < beta (600+5*i) := by
  have hm : least ≤ beta (600+5*i) := min_le (fun j => beta (600+5*j)) (by omega : i ≤ 85)
  rw [min_value] at hm
  omega

theorem gap (m e : ℝ) (h : (lower:ℝ) ≤ m + e) (k : m ≤ upper + e) :
    1816197759019321 ≤ e := by
  rw [lower_value] at h
  rw [upper_value] at k
  norm_num at h k
  linarith

end Xinghan.Grid978


