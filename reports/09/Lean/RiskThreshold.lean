import RiskGrowth

/-! Section 25. The risk threshold compares the Perron root with an
arbitrary constant baseline. The assumptions hold for all m>0 in the
square and triangular lattices. -/

open Filter Topology
noncomputable section
namespace Ninth.Risk

def critical (α β t : ℝ) :=
  (1-α^t*β^t)/(α^t + β^t - 2*α^t*β^t)

variable {a b c p t A B C m : ℝ}

private theorem den_pos (hbc : b < c) (hca : c < a) (hab : a*b < c*c) :
    c*c-a*b < c*(a+b)-2*a*b ∧ 0 < c*(a+b)-2*a*b := by
  have h : c*c-a*b < c*(a+b)-2*a*b := by
    nlinarith [mul_pos (sub_pos.mpr hca) (sub_pos.mpr hbc)]
  exact ⟨h,(sub_pos.mpr hab).trans h⟩

private theorem critical_rat (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    critical (a/c) (b/c) t =
      ((c^t)*(c^t)-(a^t)*(b^t))/((c^t)*(a^t+b^t)-2*(a^t)*(b^t)) := by
  rw [critical,Real.div_rpow ha.le hc.le,Real.div_rpow hb.le hc.le]
  have hp := Real.rpow_pos_of_pos hc t
  field_simp

private theorem rate_cut (hb : 0 < b) (hbc : b < c) (hca : c < a)
    (hab : a*b < c*c) (hp : 0 ≤ p) (hP : p < 1) :
    let k := (c*c-a*b)/(c*(a+b)-2*a*b)
    0 < k ∧ k < 1 ∧ (rate a b p < c ↔ p < k) ∧
      (rate a b p = c ↔ p = k) ∧ (c < rate a b p ↔ k < p) := by
  dsimp only
  obtain ⟨hu,hd⟩ := den_pos hbc hca hab
  obtain ⟨_,hra,_,he⟩ := rate_laws ((hb.trans hbc).trans hca) hb hp hP
  let z := c + rate a b p - p*(a+b)
  have hz : 0 < z := by
    unfold z
    nlinarith [mul_lt_mul_of_pos_right hP hb]
  have e : (c-rate a b p)*z = c*c-a*b - p*(c*(a+b)-2*a*b) := by
    unfold z
    linear_combination -he
  refine ⟨div_pos (sub_pos.mpr hab) hd,(div_lt_one hd).mpr hu,?_,?_,?_⟩
  · symm
    rw [lt_div_iff₀ hd,← sub_pos,← e,mul_pos_iff_of_pos_right hz,sub_pos]
  · symm
    rw [eq_div_iff hd.ne',← sub_eq_zero,show p*(c*(a+b)-2*a*b)-(c*c-a*b) = -((c-rate a b p)*z) by linarith,
      neg_eq_zero,mul_eq_zero,or_iff_left hz.ne',sub_eq_zero,eq_comm]
  · symm
    rw [div_lt_iff₀ hd,← sub_neg,← e,← neg_pos,← neg_mul,mul_pos_iff_of_pos_right hz,neg_pos,sub_neg]

theorem growth_compare (hb : 0 < B) (hbc : B < C) (hca : C < A)
    (hab : A*B < C*C) (hp : 0 ≤ p) (hP : p < 1) (ht : 0 < t) :
    let k := critical (A/C) (B/C) t
    0 < k ∧ k < 1 ∧ (growth A B p t < C ↔ p < k) ∧
      (growth A B p t = C ↔ p = k) ∧ (C < growth A B p t ↔ k < p) := by
  have hc := hb.trans hbc
  have ha := hc.trans hca
  have ha' := Real.rpow_pos_of_pos ha t
  have hb' := Real.rpow_pos_of_pos hb t
  have hc' := Real.rpow_pos_of_pos hc t
  have h := Real.rpow_lt_rpow (mul_pos ha hb).le hab ht
  rw [Real.mul_rpow ha.le hb.le,Real.mul_rpow hc.le hc.le] at h
  have e := rate_cut hb' (Real.rpow_lt_rpow hb.le hbc ht) (Real.rpow_lt_rpow hc.le hca ht) h hp hP
  rw [← critical_rat ha hb hc t] at e
  have hr := (rate_laws ha' hb' hp hP).1
  have hg : 0 < growth A B p t := Real.rpow_pos_of_pos hr _
  have ec : (growth A B p t)^t = rate (A^t) (B^t) p := by
    rw [growth,one_div,Real.rpow_inv_rpow hr.le ht.ne']
  dsimp only
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := e
  refine ⟨e₀,e₁,?_,?_,?_⟩
  · rw [← Real.rpow_lt_rpow_iff hg.le hc.le ht,ec,e₂]
  · rw [← Real.rpow_left_inj hg.le hc.le ht.ne',ec,e₃]
  · rw [← Real.rpow_lt_rpow_iff hc.le hg.le ht,ec,e₄]

theorem constant_growth (hc : 0 < C) (hP : p < 1) (ht : 0 < t) :
    growth C C p t = C := by
  have h : 0 < (1-p)*C^t := mul_pos (sub_pos.mpr hP) (Real.rpow_pos_of_pos hc t)
  have e : rad (C^t) (C^t) p = (2*((1-p)*C^t))^2 := by unfold rad; ring
  rw [growth,rate,e,Real.sqrt_sq (by positivity),
    show (p*(C^t+C^t)+2*((1-p)*C^t))/2 = C^t by ring,one_div,
    Real.rpow_rpow_inv hc.le ht.ne']

theorem hex_cut (hm : 0 < m) (hp : 0 ≤ p) (hP : p < 1) (ht : 0 < t) :
    let c := m^2+1
    let k := critical ((c+m)/c) ((c-m)/c) t
    let H := growth (c+m) (c-m) p t
    let J := growth c c p t
    0 < k ∧ k < 1 ∧ (H < J ↔ p < k) ∧ (H = J ↔ p = k) ∧ (J < H ↔ k < p) := by
  dsimp only
  rw [constant_growth (by positivity : 0 < m^2+1) hP ht]
  exact growth_compare (by nlinarith [sq_nonneg (2*m-1)]) (by linarith)
      (by linarith) (by nlinarith [sq_pos_of_pos hm]) hp hP ht

theorem first_cut (hm : 0 < m) :
    let c := m^2+1
    critical ((c+m)/c) ((c-m)/c) 1 = 1/2 := by
  dsimp only
  rw [critical_rat (by positivity) (by nlinarith [sq_nonneg (2*m-1)]) (by positivity),
    Real.rpow_one,Real.rpow_one,Real.rpow_one]
  have h : (m^2+1)*(m^2+1+m+(m^2+1-m))-2*(m^2+1+m)*(m^2+1-m) = 2*m^2 := by ring
  rw [h]
  field_simp
  ring

end Ninth.Risk

