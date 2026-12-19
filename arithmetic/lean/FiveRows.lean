import Center23276
namespace Xinghan.Center23276
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 32768

def read (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 + (if 3 ∣ t then w 3 else 0) +
  (if 5 ∣ t then w 5 else 0) +
  (if 7 ∣ t then w 7 else 0) +
  (if 13 ∣ t then w 13 else 0) +
  (if 15 ∣ t then w 15 else 0) +
  (if 17 ∣ t then w 17 else 0) +
  (if 19 ∣ t then w 19 else 0) +
  (if 21 ∣ t then w 21 else 0) +
  (if 35 ∣ t then w 35 else 0) +
  (if 39 ∣ t then w 39 else 0) +
  (if 51 ∣ t then w 51 else 0) +
  (if 57 ∣ t then w 57 else 0) +
  (if 65 ∣ t then w 65 else 0) +
  (if 85 ∣ t then w 85 else 0) +
  (if 91 ∣ t then w 91 else 0) +
  (if 95 ∣ t then w 95 else 0) +
  (if 105 ∣ t then w 105 else 0) +
  (if 119 ∣ t then w 119 else 0) +
  (if 133 ∣ t then w 133 else 0)

def energy (w : ℕ → ℝ) := (active.map fun t => (read w t)^2).sum

theorem formula (w : ℕ → ℝ) : energy w =
    38 * (read w 7)^2 +
    21 * (read w 13)^2 +
    15 * (read w 17)^2 +
    12 * (read w 19)^2 +
    5 * (read w 91)^2 +
    4 * (read w 119)^2 +
    2 * (read w 133)^2 +
    1 * (read w 221)^2 +
    1 * (read w 247)^2 +
    1 * (read w 1729)^2 +
    1 * (read w 5)^2 +
    1 * (read w 35)^2 +
    1 * (read w 85)^2 +
    1 * (read w 95)^2 +
    1 * (read w 11305)^2 := by
  unfold energy
  rw [(tally.map (fun t => (read w t)^2)).sum_eq]
  simp only [target,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  norm_num

theorem dual (w : ℕ → ℝ) :
    (9808902) * read w 7 +
    (46267011) * read w 13 +
    (29197155) * read w 17 +
    (28747968) * read w 19 +
    (1869210) * read w 91 +
    (-5839056) * read w 119 +
    (-3969846) * read w 133 +
    (-23358099) * read w 221 +
    (-22908912) * read w 247 +
    (-1869210) * read w 1729 +
    (11678112) * read w 5 +
    (-5839056) * read w 35 +
    (-5839056) * read w 85 +
    (-5839056) * read w 95 +
    (5839056) * read w 11305 = 57945123 := by
  norm_num [read, Nat.dvd_iff_mod_eq_zero]
  ring

theorem lower (w : ℕ → ℝ) : 57945123/27507767 ≤ energy w := by
  rw [formula]
  linarith only [dual w,
    sq_nonneg (read w 7 - (258129) / 27507767),
    sq_nonneg (read w 13 - (2203191) / 27507767),
    sq_nonneg (read w 17 - (1946477) / 27507767),
    sq_nonneg (read w 19 - (2395664) / 27507767),
    sq_nonneg (read w 91 - (373842) / 27507767),
    sq_nonneg (read w 119 - (-1459764) / 27507767),
    sq_nonneg (read w 133 - (-1984923) / 27507767),
    sq_nonneg (read w 221 - (-23358099) / 27507767),
    sq_nonneg (read w 247 - (-22908912) / 27507767),
    sq_nonneg (read w 1729 - (-1869210) / 27507767),
    sq_nonneg (read w 5 - (11678112) / 27507767),
    sq_nonneg (read w 35 - (-5839056) / 27507767),
    sq_nonneg (read w 85 - (-5839056) / 27507767),
    sq_nonneg (read w 95 - (-5839056) / 27507767),
    sq_nonneg (read w 11305 - (5839056) / 27507767)]

def opt (n : ℕ) : ℝ :=
  if n = 1 then 27507767/27507767 else
  if n = 5 then -15829655/27507767 else
  if n = 7 then -27249638/27507767 else
  if n = 13 then -25304576/27507767 else
  if n = 17 then -25561290/27507767 else
  if n = 19 then -25112103/27507767 else
  if n = 35 then 9732470/27507767 else
  if n = 85 then 8044122/27507767 else
  if n = 91 then 25420289/27507767 else
  if n = 95 then 7594935/27507767 else
  if n = 119 then 23843397/27507767 else
  if n = 133 then 22869051/27507767 else 0

theorem optimum : energy opt = 57945123/27507767 := by
  rw [formula]
  norm_num [read,opt,Nat.dvd_iff_mod_eq_zero]

end
end Xinghan.Center23276
