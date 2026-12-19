import LogScale

namespace Xinghan.Stable
variable {c : ℕ → ℝ} {D : ℝ}

structure Coarse (c : ℕ → ℝ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  embed : ∀ a b : ℕ, 0 < a → a ≤ b → c a ≤ c b + D
  join : ∀ a b : ℕ, 0 < a → 0 < b → |c (a*b) - (c a + c b)| ≤ D

theorem repeat_bound (hc : Coarse c D) {a : ℕ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    |c (a^n) - (n:ℝ)*c a| ≤ ((n:ℝ)-1)*D := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ,Nat.cast_succ]
    have hj := hc.join (a^n) a (by positivity) ha
    rw [abs_le] at hj ih ⊢
    constructor <;> linarith

noncomputable def lower (c : ℕ → ℝ) (D : ℝ) (a : ℕ) (n : ℕ) := (c (a^n) - D) / n
noncomputable def upper (c : ℕ → ℝ) (D : ℝ) (a : ℕ) (n : ℕ) := (c (a^n) + D) / n
noncomputable def rate (c : ℕ → ℝ) (D : ℝ) (a : ℕ) :=
  sSup (lower c D a '' Set.Ioi (0:ℕ))

theorem interval (hc : Coarse c D) {a n m : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hm : 0 < m) : lower c D a n ≤ upper c D a m := by
  have h₁ := (abs_le.mp (repeat_bound hc (show 0 < a^n by positivity) hm)).1
  have h₂ := (abs_le.mp (repeat_bound hc (show 0 < a^m by positivity) hn)).2
  rw [← pow_mul] at h₁ h₂
  rw [Nat.mul_comm m n] at h₂
  unfold lower upper
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [hc.nonneg]

theorem bounded (hc : Coarse c D) {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    |c (a^n) - (n:ℝ)*rate c D a| ≤ D := by
  have hnon : (lower c D a '' Set.Ioi (0:ℕ)).Nonempty :=
    ⟨_,Set.mem_image_of_mem _ hn⟩
  have hs : ∀ x ∈ lower c D a '' Set.Ioi (0:ℕ), x ≤ upper c D a n := by
    rintro _ ⟨m,hm,rfl⟩
    exact interval hc ha hm hn
  have hup : rate c D a ≤ upper c D a n := csSup_le hnon hs
  have hlo : lower c D a n ≤ rate c D a :=
    le_csSup ⟨_,hs⟩ (Set.mem_image_of_mem _ hn)
  unfold lower at hlo
  unfold upper at hup
  rw [div_le_iff₀ (by positivity)] at hlo
  rw [le_div_iff₀ (by positivity)] at hup
  rw [abs_le]
  constructor <;> linarith

theorem amplify {x y C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, 0 < n → (n:ℝ)*x ≤ n*y + C) : x ≤ y := by
  by_contra! hxy
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (x-y))
  have hn' : 0 < (n:ℝ) := (div_nonneg hc (sub_nonneg.mpr hxy.le)).trans_lt hn
  have := h n (by exact_mod_cast hn')
  linarith [(div_lt_iff₀ (sub_pos.mpr hxy)).mp hn]

theorem mono_rate (hc : Coarse c D) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    rate c D a ≤ rate c D b := by
  apply amplify (show 0 ≤ 3*D by linarith [hc.nonneg])
  intro n hn
  have h := hc.embed (a^n) (b^n) (by positivity) (Nat.pow_le_pow_left hab n)
  linarith [(abs_le.mp (bounded hc ha hn)).1,
    (abs_le.mp (bounded hc (ha.trans_le hab) hn)).2]

theorem serial_rate (hc : Coarse c D) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rate c D (a*b) = rate c D a + rate c D b := by
  apply le_antisymm <;> apply amplify (show 0 ≤ 4*D by linarith [hc.nonneg]) <;>
    intro n hn <;>
    have hj := hc.join (a^n) (b^n) (by positivity) (by positivity) <;>
    have hx := bounded hc ha hn <;> have hy := bounded hc hb hn <;>
    have hz := bounded hc (Nat.mul_pos ha hb) hn <;> rw [mul_pow] at hz <;>
    rw [abs_le] at hj hx hy hz <;> linarith

theorem proportional (hc : Coarse c D) (h : 0 < rate c D 2) {a : ℕ} (ha : 0 < a) :
    rate c D a = rate c D 2 / Real.log 2 * Real.log a := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := rate c D 2 / Real.log 2
  have hk : 0 < k := by unfold k; positivity
  have ht : Tariff (fun n => rate c D n / k) := by
    constructor
    · exact fun _ _ hx hxy => div_le_div_of_nonneg_right (mono_rate hc hx hxy) hk.le
    · intro x y hx hy
      rw [serial_rate hc hx hy,add_div]
    · unfold k
      field_simp
  have ht' := tariff_unique _ ht a ha
  change rate c D a / k = _ at ht'
  rw [div_eq_iff hk.ne'] at ht'
  exact ht'.trans (mul_comm _ _)

theorem calibrated (hc : Coarse c D) (h : 0 < rate c D 2) {a : ℕ} (ha : 0 < a) :
    |c a - rate c D 2 / Real.log 2 * Real.log a| ≤ D := by
  have t := bounded hc ha (show 0 < 1 by decide)
  rw [proportional hc h ha] at t
  simpa using t

theorem from_once (hc : Coarse c D) {t a : ℕ} (ht : 0 < t) (hd : D < c (2^t))
    (ha : 0 < a) : |c a - rate c D 2 / Real.log 2 * Real.log a| ≤ D := by
  apply calibrated hc _ ha
  have hw := (abs_le.mp (bounded hc (show 0 < 2 by decide) ht)).2
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) t) hn]

theorem repeat_rate (hc : Coarse c D) {a : ℕ} (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) : |c (a^n) / n - rate c D a| ≤ D / n := by
  rw [div_sub' (show (n:ℝ) ≠ 0 by positivity),abs_div, abs_of_pos (show (0:ℝ)<n by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact bounded hc ha hn

end Xinghan.Stable
