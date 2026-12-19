import Mathlib

namespace Xinghan.Grid980

def up (t : ℕ) : ℕ := 800 * 10000 * 10^18 / ((t-200)*(t-400)) + 1
def beta (i : ℕ) : ℕ :=
  (8*(3*(3133-i-10)-(6868-i))*10000*10^18)/(3*(6868-i-200)^2) - up (6867-i-10)

def score (i j : ℕ) : ℕ :=
  if i+j+3132 ≤ 5000 ∨ 2*i ≤ j+10 ∨ 2*j ≤ i+10 then 0
  else
    let a := i+j
    let b := i+j+20
    let lo := max (6*2600) (max (3*(6868-a)) (6*(6868-2*a)))
    let hi := min (6*3120) (min (4*(6867-b)) (6*6867-9*b))
    let coeff := (8*(hi-lo)*10000*10^18)/(6*(6868-a-200)^2) - up (6867-b)
    coeff*100/(2*(i+10)*(j+10))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def bottom (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => min (bottom f n) (f (n+1))

def lower : ℕ := total (fun i => total (fun j =>
    score (610+10*i) (610+10*j)) 73) 73
def upper : ℕ := total (fun j => up (6867-(2600+j)-1)/(2600+j)+1) 520
def least : ℕ := bottom (fun i => beta (610+10*i)) 47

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

theorem min_value : least = 24435137536633678 := by decide +kernel
theorem upper_value : upper = 106337238878896182 := by decide +kernel
theorem lower_value : lower = 118504848824505736 := by decide +kernel

theorem all_pos (i : ℕ) (h : i < 48) :
    24400000000000000 < beta (610+10*i) := by
  have hm : least ≤ beta (610+10*i) := min_le (fun j => beta (610+10*j)) (by omega : i ≤ 47)
  rw [min_value] at hm
  omega

theorem gap (m e : ℝ) (h : (lower:ℝ) ≤ m + e) (k : m ≤ upper + e) :
    6083804972804777 ≤ e := by
  rw [lower_value] at h
  rw [upper_value] at k
  norm_num at h k
  linarith

end Xinghan.Grid980

