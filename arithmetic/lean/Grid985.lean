import Mathlib

namespace Xinghan.Grid985

def up (t : ℕ) : ℕ := 600 * 10000 * 10^18 / ((t-150)*(t-300)) + 1
def beta (i : ℕ) : ℕ :=
  (8*(3*(3183-i-10)-(6818-i))*10000*10^18)/(3*(6818-i-150)^2) - up (6817-i-10)

def score (i j : ℕ) : ℕ :=
  if i+j+3182 ≤ 5000 ∨ 2*i ≤ j+10 ∨ 2*j ≤ i+10 then 0
  else
    let a := i+j
    let b := i+j+20
    let lo := max (6*2730) (max (3*(6818-a)) (6*(6818-2*a)))
    let hi := min (6*3170) (min (4*(6817-b)) (6*6817-9*b))
    let coeff := (8*(hi-lo)*10000*10^18)/(6*(6818-a-150)^2) - up (6817-b)
    coeff*100/(2*(i+10)*(j+10))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def bottom (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => min (bottom f n) (f (n+1))

def lower : ℕ := total (fun i => total (fun j =>
    score (610+10*i) (610+10*j)) 63) 63
def upper : ℕ := total (fun j => up (6817-(2730+j)-1)/(2730+j)+1) 440
def least : ℕ := bottom (fun i => beta (610+10*i)) 62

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

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

theorem min_value : least = 7814042765584159 := by decide +kernel
theorem upper_value : upper = 67696835879631725 := by decide +kernel
theorem lower_value : lower = 69964203217466069 := by decide +kernel

theorem all_pos (i : ℕ) (h : i < 63) :
    7800000000000000 < beta (610+10*i) := by
  have hm : least ≤ beta (610+10*i) := min_le (fun j => beta (610+10*j)) (by omega : i ≤ 62)
  rw [min_value] at hm
  omega

theorem gap (m e : ℝ) (h : (lower:ℝ) ≤ m + e) (k : m ≤ upper + e) :
    1133683668912172 ≤ e := by
  rw [lower_value] at h
  rw [upper_value] at k
  norm_num at h k
  linarith

end Xinghan.Grid985
