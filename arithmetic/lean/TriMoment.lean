import Mathlib

set_option autoImplicit false

namespace Xinghan.ThirdMoment

noncomputable def score (y : ℝ) : ℝ := (1/4-y)*(1-y)
def slope (q : ℝ) : ℝ := 0.08-1.56*q
def linear (q : ℝ) : ℝ := -1.44+1.45*q
def curvature (q : ℝ) : ℝ := 1+3.9*q
def charge (q s u : ℝ) : ℝ :=
  0.255 + slope q*s + linear q*u + curvature q*u^2

theorem end_left (q u : ℝ) (l : 1/4 ≤ q) (h : q ≤ 1/3) :
    score u ≤ charge q u u := by
  let z := 12*q-3
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ 1 := by unfold z; linarith
  have hn : 0 ≤ -121*z^2/1440000 + 191*z/48000 + 19/32000 := by
    nlinarith only [hz,mul_le_mul_of_nonneg_right hz' hz]
  have hid : 4*(curvature q-1)*(charge q u u - score u) =
      (2*(curvature q-1)*u + slope q + linear q + 1.25)^2 +
      (-121*z^2/1440000 + 191*z/48000 + 19/32000) := by
    unfold z charge slope linear curvature score
    ring
  have hp : 0 < 4*(curvature q-1) := by unfold curvature; linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by rw [hid]; exact add_nonneg (sq_nonneg _) hn) hp)

theorem end_right (q u : ℝ) (l : 1/4 ≤ q) (h : q ≤ 1/3) :
    score (1-q) ≤ charge q (1-q) u := by
  let z := 12*q-3
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ 1 := by unfold z; linarith
  have hn : 0 ≤ 91*z^3/18000 - 14389*z^2/288000 + 809*z/16000 + 679/160000 := by
    nlinarith only [hz,mul_le_mul_of_nonneg_right hz' hz,pow_nonneg hz 3]
  have hid : 4*curvature q*(charge q (1-q) u - score (1-q)) =
      (2*curvature q*u + linear q)^2 +
      (91*z^3/18000 - 14389*z^2/288000 + 809*z/16000 + 679/160000) := by
    unfold z charge slope linear curvature score
    ring
  have hp : 0 < 4*curvature q := by unfold curvature; linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by rw [hid]; exact add_nonneg (sq_nonneg _) hn) hp)

theorem one_large (q s u y : ℝ) (l : 1/4 ≤ q) (h : q ≤ 1/3)
    (hu : u ≤ y) (hs : s ≤ y) (hy : y ≤ 1-q) :
    score y ≤ charge q s u := by
  have low := end_left q u l h
  have high := end_right q u l h
  have mid : score y ≤ charge q y u := by
    rcases le_or_gt (y+u-1.25) (slope q) with h1|h1
    · unfold charge score at low ⊢
      nlinarith only [low,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)]
    · have h2 : slope q ≤ y+(1-q)-1.25 := by linarith
      unfold charge score at high ⊢
      nlinarith only [high,mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy)]
  have hb : slope q ≤ 0 := by unfold slope; linarith
  unfold charge at mid ⊢
  linarith only [mid,mul_le_mul_of_nonpos_left hs hb]

theorem two_large (q r s t u v y : ℝ)
    (lq : 1/4 ≤ q) (hq : q ≤ 1/3) (lr : 1/4 ≤ r) (hr : r ≤ 1/3)
    (hu : u ≤ y) (hv : v ≤ y) (hs : s ≤ y) (ht : t ≤ y)
    (hy : y ≤ 1-q-r) :
    score y ≤ charge q s u + charge r t v := by
  rcases le_or_gt y (1/4) with h1 | h1
  · have h2 := one_large q s u y lq hq hu hs (by linarith)
    have h3 := one_large r t v y lr hr hv ht (by linarith)
    have h4 : 0 ≤ score y := by
      unfold score
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have m (a b c : ℝ) (la : 1/4 ≤ a) (ha : a ≤ 1/3) (hb : b ≤ y) :
      score (1-a) + slope a*(y-1+a) ≤ charge a b c := by
    have hz := end_right a c la ha
    have hn : slope a ≤ 0 := by unfold slope; linarith
    unfold charge at hz ⊢
    nlinarith only [hz,mul_le_mul_of_nonpos_left hb hn]
  have hp := m q s u lq hq hs
  have hq' := m r t v lr hr ht
  have hz : score y ≤ score (1-q)+slope q*(y-1+q)+score (1-r)+slope r*(y-1+r) := by
    have hid : score (1-q)+slope q*(y-1+q)+score (1-r)+slope r*(y-1+r)-score y =
      (1-q-r-y)*(y-0.41+0.56*(q+r)) + 1.12*q*r-0.08*(q+r) := by
      unfold score slope
      ring
    apply sub_nonneg.mp
    rw [hid]
    have he : 0 ≤ (1-q-r-y)*(y-0.41+0.56*(q+r)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [he,mul_le_mul lq lr (by norm_num : (0:ℝ) ≤ 1/4)
      (by linarith : 0 ≤ q),hq,hr]
  linarith only [hp,hq',hz]

theorem moment_main (q : ℝ) :
    0.255 + slope q*(1/2-q) + linear q*((1/2-q)/2) +
      curvature q*(3*(1/2-q)^2/8) =
      117*q^3/80 -101*q^2/400 +341*q/1600 +23/800 := by
  unfold slope linear curvature
  ring

theorem strict_supply (l : ℝ) (hl : l ≤ 0.288) :
    (0.0001:ℝ) < 1/32 - (5083/230400 + 23*l/800) - 0.000751 := by
  linarith

theorem cross_charge (a b f p : ℝ)
    (ha : |a| ≤ 1/16) (hb : |b| ≤ 1/16) (hf : |f| ≤ 1/16)
    (h : f = a+b-1+p) :
    13/16 ≤ p := by
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hf).1,h]

theorem no_large (y : ℝ) (hu : y ≤ 1) (hl : 0.249 ≤ y) :
    score y ≤ 0.000751 := by
  rcases le_or_gt y (1/4) with h|h
  · unfold score
    have hl' : 1/4-y ≤ 0.001 := by linarith
    have h' : 0 ≤ 1-y := by linarith
    linarith only [mul_le_mul_of_nonneg_right hl' h',hl]
  · unfold score
    have : (1/4-y)*(1-y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)
    linarith

theorem three_large (q r t s z b u v w y : ℝ) (lq : 1/4 ≤ q) (hq : q ≤ 1/3)
    (lr : 1/4 ≤ r) (hr : r ≤ 1/3) (lt : 1/4 ≤ t) (ht : t ≤ 1/3)
    (hu : u ≤ y) (hv : v ≤ y) (hw : w ≤ y)
    (hs : s ≤ y) (hz : z ≤ y) (hb : b ≤ y)
    (hy : y ≤ 1-q-r-t) :
    score y ≤ charge q s u + charge r z v + charge t b w := by
  have h1 := two_large q r s z u v y lq hq lr hr hu hv hs hz (by linarith)
  have h2 := one_large t b w y lt ht hw hb (by linarith)
  have h3 : 0 ≤ score y := mul_nonneg (by linarith : 0 ≤ 1/4-y) (by linarith : 0 ≤ 1-y)
  linarith

theorem fresh_bridge {ι : Type*} (past current next row edge : Set ι)
    (allowed : row ∩ past ⊆ current) (hit : edge ⊆ row)
    (out : ¬ edge ⊆ current) (out' : ¬ edge ⊆ next) :
    (¬ edge ⊆ past) ∧ ∀ later : Set ι, later ∩ row ⊆ next → ¬ edge ⊆ later := by
  constructor
  · intro h
    apply out
    exact fun _ hi => allowed ⟨hit hi,h hi⟩
  · intro later h hl
    apply out'
    exact fun _ hi => h ⟨hl hi,hit hi⟩

theorem integral_primitive (l : ℝ) :
    ((117:ℝ)/240 * ((1/3)^3-(1/4)^3) -101/800*((1/3)^2-(1/4)^2)
       +341/1600*(1/3-1/4)+23*l/800) = 5083/230400+23*l/800 := by
  ring

theorem log_upper : Real.log ((4:ℝ)/3) < 0.288 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 4/3)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.288) 6
  apply lt_of_lt_of_le _ h
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem edge_positive {ι : Type*} (s : Finset ι) (w : ι → ℝ) (K : ℝ)
    (hc : (s.card : ℝ) ≤ K) (hk : 0 < K) (hp : 13/16 ≤ ∑ i ∈ s, w i) :
    ∃ i ∈ s, 1/(2*K) < w i := by
  by_contra! h
  have h' := Finset.sum_le_card_nsmul s w _ h
  rw [nsmul_eq_mul] at h'
  have hs : (s.card : ℝ)*(1/(2*K)) ≤ 1/2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)
  linarith

/-- The degree criterion obtained from a triangle-free support, using ordered edges. -/
theorem weighted_mantel {ι : Type*} (s : Finset ι) (w d : ι → ℝ) (m e : ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i)
    (hm : m = ∑ i ∈ s, w i) (he : e = ∑ i ∈ s, w i*d i)
    (ht : 2*(∑ i ∈ s, w i * (d i)^2) ≤ m*e) :
    2*e ≤ m^2 := by
  have hm' : 0 ≤ m := by rw [hm]; exact Finset.sum_nonneg h
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*d i)
  have h1 : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i)*d i) = e := by
    rw [he]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,← sq,Real.sq_sqrt (h i hi)]
  have h2 : ∑ i ∈ s, Real.sqrt (w i)^2 = m := by
    rw [hm]
    exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (h i hi)
  have h3 : ∑ i ∈ s, (Real.sqrt (w i)*d i)^2 = ∑ i ∈ s, w i*(d i)^2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow,Real.sq_sqrt (h i hi)]
  rw [h1,h2,h3] at hsq
  rcases le_or_gt e 0 with hn|hp
  · linarith [sq_nonneg m]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hsq,mul_le_mul_of_nonneg_left ht hm']

noncomputable def cubic (x : ℝ) : ℝ := (1-3*x/4)*(1-0.3*x)^2
def square_fee (u : ℝ) : ℝ := (1-0.648*u)^2

theorem cubic_charge (x u : ℝ) (hx : 0 ≤ x) (hu : u ≤ x) :
    cubic x ≤ square_fee u := by
  rcases le_or_gt x (4/3) with h|h
  · have hi : 0 ≤ 1-0.648*x := by linarith
    have hxs : square_fee x ≤ square_fee u := by
      unfold square_fee
      exact pow_le_pow_left₀ hi (by linarith) 2
    have hz : 0 ≤ 0.054-0.120096*x+0.0675*x^2 := by
      nlinarith only [sq_nonneg (0.135*x-0.120096)]
    apply le_trans _ hxs
    unfold cubic square_fee
    nlinarith only [mul_nonneg hx hz]
  · unfold cubic square_fee
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-3*x/4 ≤ 0)
      (sq_nonneg _)).trans (sq_nonneg _)

theorem cubic_nonpos (x : ℝ) (hx : 4/3 ≤ x) : cubic x ≤ 0 := by
  unfold cubic
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem cubic_average :
    (1-1.35*1+0.54*(1.5:ℝ)-0.0675*(17/6)) = 0.26875 := by norm_num

theorem cubic_margin :
    (0.0009:ℝ) < 0.26875 -
      (Real.log 2 - 0.648*(3*Real.log 2-1) + 3*0.648^2/8*(9*Real.log 2-4.5)) := by
  have hl : Real.log 2 < 0.694 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.694) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [hl]

end Xinghan.ThirdMoment

#print axioms Xinghan.ThirdMoment.end_left
#print axioms Xinghan.ThirdMoment.end_right
#print axioms Xinghan.ThirdMoment.one_large
#print axioms Xinghan.ThirdMoment.two_large
#print axioms Xinghan.ThirdMoment.moment_main
#print axioms Xinghan.ThirdMoment.strict_supply
#print axioms Xinghan.ThirdMoment.cross_charge

#print axioms Xinghan.ThirdMoment.no_large
#print axioms Xinghan.ThirdMoment.three_large
#print axioms Xinghan.ThirdMoment.fresh_bridge

#print axioms Xinghan.ThirdMoment.integral_primitive
#print axioms Xinghan.ThirdMoment.log_upper
#print axioms Xinghan.ThirdMoment.edge_positive

#print axioms Xinghan.ThirdMoment.weighted_mantel

#print axioms Xinghan.ThirdMoment.cubic_charge
#print axioms Xinghan.ThirdMoment.cubic_nonpos
#print axioms Xinghan.ThirdMoment.cubic_average
#print axioms Xinghan.ThirdMoment.cubic_margin

