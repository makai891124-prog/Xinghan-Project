import Center23460
namespace Xinghan.Center23460
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 32768

def read (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 + (if 7 ∣ t then w 7 else 0) +
  (if 11 ∣ t then w 11 else 0) +
  (if 13 ∣ t then w 13 else 0) +
  (if 19 ∣ t then w 19 else 0) +
  (if 77 ∣ t then w 77 else 0) +
  (if 91 ∣ t then w 91 else 0) +
  (if 133 ∣ t then w 133 else 0) +
  (if 143 ∣ t then w 143 else 0)

def energy (w : ℕ → ℝ) := (active.map fun t => (read w t)^2).sum

theorem formula (w : ℕ → ℝ) : energy w =
    101 * (read w 7)^2 +
    57 * (read w 11)^2 +
    43 * (read w 13)^2 +
    32 * (read w 19)^2 +
    15 * (read w 77)^2 +
    13 * (read w 91)^2 +
    7 * (read w 133)^2 +
    6 * (read w 143)^2 +
    2 * (read w 209)^2 +
    3 * (read w 247)^2 +
    1 * (read w 1463)^2 := by
  unfold energy
  rw [(tally.map (fun t => (read w t)^2)).sum_eq]
  simp only [target,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  norm_num

theorem five (a b c : ℝ) : 411360/99703 ≤
    57*a^2+43*b^2+32*c^2+2*(a+c-1)^2+3*(b+c-1)^2 := by
  have e : 57*a^2+43*b^2+32*c^2+2*(a+c-1)^2+3*(b+c-1)^2 =
      411360/99703 + (57*(a-2944/99703)^2+43*(b-5664/99703)^2+
        32*(c-12855/99703)^2+2*((a-2944/99703)+(c-12855/99703))^2+
        3*((b-5664/99703)+(c-12855/99703))^2) := by ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

theorem lower (w : ℕ → ℝ) : 411360/99703 ≤ energy w := by
  have h : read w 209 = read w 11 + read w 19 - 1 := by
    norm_num [read,Nat.dvd_iff_mod_eq_zero]
    <;> ring
  have k : read w 247 = read w 13 + read w 19 - 1 := by
    norm_num [read,Nat.dvd_iff_mod_eq_zero]
    <;> ring
  rw [formula,h,k]
  linarith only [five (read w 11) (read w 13) (read w 19),
    sq_nonneg (read w 7), sq_nonneg (read w 77), sq_nonneg (read w 91), sq_nonneg (read w 133), sq_nonneg (read w 143), sq_nonneg (read w 1463)]

def opt (n : ℕ) : ℝ :=
  if n = 1 then 1 else
  if n = 7 then -1 else
  if n = 11 then -96759/99703 else
  if n = 13 then -94039/99703 else
  if n = 19 then -86848/99703 else
  if n = 77 then 96759/99703 else
  if n = 91 then 94039/99703 else
  if n = 133 then 86848/99703 else
  if n = 143 then 91095/99703 else 0

theorem optimum : energy opt = 411360/99703 := by
  rw [formula]
  norm_num [read,opt,Nat.dvd_iff_mod_eq_zero]

end
end Xinghan.Center23460
