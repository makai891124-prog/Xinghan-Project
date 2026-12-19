import Mathlib

namespace Xinghan.SieveGain
open Set

/-- Defects D=1-f, E=F-1 of the dimension-one sieve.  We only need
the delay system on the closed segment [2,10]. -/
structure Delay (D E : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (1:ℝ) 10, 0 ≤ D x
  cont : ContinuousOn (fun x => x * D x) (Icc (2:ℝ) 10)
  diff : ∀ x ∈ Ioo (2:ℝ) 10, HasDerivAt (fun y => y * D y) (-E (x-1)) x

variable {D E : ℝ → ℝ}

theorem interval (h : Delay D E) {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y)
    (hy : y ≤ 10) :
    ∃ t ∈ Ioo x y, x*D x = y*D y + E (t-1)*(y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun a => a*D a)
    (fun a => -E (a-1)) hxy (h.cont.mono (Icc_subset_Icc hx hy))
    (fun a ha => h.diff a ⟨hx.trans_lt ha.1,ha.2.trans_le hy⟩)
  rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at he
  exact ⟨t,ht,by linarith⟩

theorem back (h : Delay D E) (ha : AntitoneOn E (Icc 1 10))
    {u c : ℝ} (lo : 2 ≤ u) (hi : u ≤ 9) (_hc : 0 ≤ c)
    (prev : c ≤ E (u - 7/8)) : c/72 ≤ D u := by
  obtain ⟨t,ht,he⟩ := interval h lo (show u < u+1/8 by linarith) (by linarith)
  have ep : c ≤ E (t-1) := by
    exact prev.trans (ha ⟨by linarith [ht.1],by linarith [ht.2]⟩ ⟨by linarith,by linarith⟩ (by linarith [ht.2]))
  have hp := h.pos (u+1/8) ⟨by linarith,by linarith⟩
  have hd := h.pos u ⟨by linarith,by linarith⟩
  rw [show u+1/8-u = (1:ℝ)/8 by ring] at he
  nlinarith [mul_nonneg (show 0 ≤ u+1/8 by linarith) hp,
    mul_le_mul_of_nonneg_right hi hd]

theorem decrease (h : Delay D E) (e : Delay E D) (hzero : ∀ x ∈ Icc (1:ℝ) 2, D x = 1) :
    AntitoneOn D (Icc 1 10) := by
  have step {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) (hy : y ≤ 10) : D y ≤ D x := by
    obtain ⟨t,ht,he⟩ := interval h hx hxy hy
    have h₁ := e.pos (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h₂ := h.pos y ⟨by linarith,hy⟩
    apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
    nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hxy.le),mul_le_mul_of_nonneg_right hxy.le h₂]
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with eq|lt
  · rw [eq]
  rcases le_total 2 x with l|l
  · exact step l lt hy.2
  rw [hzero x ⟨hx.1,l⟩]
  rcases le_or_gt y 2 with r|r
  · exact (hzero y ⟨hy.1,r⟩).le
  exact (step le_rfl r hy.2).trans (hzero 2 ⟨by norm_num,le_rfl⟩).le

theorem eight (h : Delay D E) (e : Delay E D) (hd : AntitoneOn D (Icc 1 10))
    (he : AntitoneOn E (Icc 1 10)) (init : D 2 = 1) : 1/72^8 ≤ D 9 := by
  have p (i : ℕ) (hi : i ≤ 4) : (1:ℝ)/72^(2*i) ≤ D (2 + 7*i/4) := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
      have h₁ := back e hd (u:=2+7*(i:ℝ)/4+7/8) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
        (by linarith) (c:=1/72^(2*i)) (by positivity) (by rw [add_sub_cancel_right];exact ih (by omega))
      have h₂ := back h he (u:=2+7*(i:ℝ)/4+7/8+7/8) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
        (by linarith) (c:=1/72^(2*i)/72) (by positivity) (by rw [add_sub_cancel_right];exact h₁)
      rw [Nat.cast_succ,show 2+7*((i:ℝ)+1)/4=2+7*i/4+7/8+7/8 by ring,
        Nat.mul_succ,pow_add]
      convert h₂ using 1
      ring
  have z := p 4 (by decide)
  norm_num at z ⊢
  exact z

end Xinghan.SieveGain
