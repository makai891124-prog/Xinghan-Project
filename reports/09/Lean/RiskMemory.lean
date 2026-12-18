import RiskGrowth
/-! An additional independent bit must be retained for each + sign.
The realized sign word is available as side information. For a fixed
word of k plus signs this multiplies all endpoint counts by the same
factor 2^k. The common factor still changes the order of mean growth. -/

open Filter Topology Seventh.Path Seventh.Turn Fourth Sixth.Response
open Eighth.Reserve Eighth.Choice
noncomputable section
namespace Ninth.Risk

def charged (U V : Op) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Word n, fullWeight p p n w * (cost 2 1 n w.1 w.2 *
    (count (compose U V n w.1 w.2) : ℝ))

theorem cost_product (a b A B : ℝ) (n : ℕ) (c : Bool) (u : Tail n) :
    cost a b n c u * cost A B n c u = cost (a*A) (b*B) n c u := by
  induction n generalizing c with
  | zero => cases c <;> rfl
  | succ n ih =>
    rw [cost,cost,cost,← ih]
    cases c <;> simp [one] <;> ring

theorem charged_eq (U V : Op) (p : ℝ) (n : ℕ) :
    charged U V p n = total (2*(count U : ℝ)) (count V) p n := by
  rw [charged,Fintype.sum_prod_type,Fintype.sum_bool,total]
  simp only [fullWeight,← cost_eq_count,cost_product,one_mul,mul_assoc,← Finset.mul_sum,row]
  ring

variable {p : ℝ}

theorem charged_limit {U V : Op} (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 ≤ p) (hP : p < 1) :
    Tendsto (fun n : ℕ => (charged U V p n)^(1/((n:ℝ)+1)))
      atTop (𝓝 (rate (2*(count U:ℝ)) (count V) p)) := by
  simp only [charged_eq]
  exact total_limit (by positivity) (by positivity) hp hP

theorem memory_cut (hp : 0 ≤ p) (hP : p < 1) :
    let J := rate 10 5 p
    let H := rate 14 3 p
    (H < J ↔ 55*p^2+16*p < 8) ∧
    (H = J ↔ 55*p^2+16*p = 8) ∧
    (J < H ↔ 8 < 55*p^2+16*p) := by
  obtain ⟨hx,hxa,_,ex⟩ := rate_laws (by norm_num : (0:ℝ) < 10)
    (by norm_num : (0:ℝ) < 5) hp hP
  obtain ⟨_,hya,_,ey⟩ := rate_laws (by norm_num : (0:ℝ) < 14)
    (by norm_num : (0:ℝ) < 3) hp hP
  let x := rate 10 5 p
  let y := rate 14 3 p
  have hd : 0 < y+x-17*p := by unfold x y; linarith
  have e₁ : (y-x)*(y+x-17*p) = 2*x*(55*p-2*x)/25 := by
    unfold x y
    linear_combination ey - 21/25*ex
  have e₂ : (55*p-2*x)*(25*p+2*x) = 25*(55*p^2+16*p-8) := by
    unfold x
    linear_combination -4*ex
  have he : (y-x)*((y+x-17*p)*(25*p+2*x)) = (55*p^2+16*p-8)*(2*x) := by
    linear_combination (25*p+2*x)*e₁ + (2*x/25)*e₂
  have hx' : 0 < x := hx
  have hw : 0 < (y+x-17*p)*(25*p+2*x) := by positivity
  have hv : 0 < 2*x := by positivity
  change (y < x ↔ _) ∧ (y = x ↔ _) ∧ (x < y ↔ _)
  refine ⟨?_,?_,?_⟩
  · rw [← sub_neg,← neg_pos,← mul_pos_iff_of_pos_right hw,neg_mul,he,← neg_mul,
      mul_pos_iff_of_pos_right hv,neg_pos,sub_neg]
  · rw [← sub_eq_zero,← mul_eq_zero_iff_right hw.ne',he,mul_eq_zero,
      or_iff_left hv.ne',sub_eq_zero]
  · rw [← sub_pos,← mul_pos_iff_of_pos_right hw,he,mul_pos_iff_of_pos_right hv,sub_pos]

theorem bare_cut (hp : 0 ≤ p) (hP : p < 1) :
    rate 7 3 p < rate 5 5 p ↔ 2*p < 1 := by
  obtain ⟨_,hx,_,ex⟩ := rate_laws (by norm_num : (0:ℝ) < 7)
    (by norm_num : (0:ℝ) < 3) hp hP
  obtain ⟨hy,_,_,ey⟩ := rate_laws (by norm_num : (0:ℝ) < 5)
    (by norm_num : (0:ℝ) < 5) hp hP
  have hd : 0 < rate 7 3 p + rate 5 5 p -10*p := by
    have hy' := (rate_laws (by norm_num : (0:ℝ) < 5)
      (by norm_num : (0:ℝ) < 5) hp hP).2.1
    linarith
  have he : (rate 5 5 p - rate 7 3 p)*(rate 7 3 p + rate 5 5 p -10*p) =
      (1-2*p)*4 := by linear_combination ey - ex
  rw [← sub_pos,← mul_pos_iff_of_pos_right hd,he,
    mul_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 4),sub_pos]

theorem memory_reversal :
    rate 7 3 (1/3) < rate 5 5 (1/3) ∧ rate 10 5 (1/3) < rate 14 3 (1/3) := by
  have h : (0:ℝ) ≤ 1/3 := by norm_num
  have h' : (1:ℝ)/3 < 1 := by norm_num
  exact ⟨(bare_cut h h').mpr (by norm_num),(memory_cut h h').2.2.mpr (by norm_num)⟩

end Ninth.Risk

