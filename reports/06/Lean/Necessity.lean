import Tax
import Obstruction

open scoped ComplexConjugate
open Filter Topology Fourth
noncomputable section
namespace Fifth

theorem tax_lip (x y : ℂ) : |tax x - tax y| ≤ 2*‖x-y‖ := by
  have hr := (abs_abs_sub_abs_le_abs_sub x.re y.re).trans (Complex.abs_re_le_norm (x-y))
  have hi := (abs_abs_sub_abs_le_abs_sub x.im y.im).trans (Complex.abs_im_le_norm (x-y))
  unfold tax
  rw [abs_le] at *
  constructor <;> linarith

theorem tax_scaled (r : ℝ) (hr : 0 ≤ r) (z : Circle) :
    tax ((r:ℂ)*z) = r*taxi z := by
  simp [tax,taxi,abs_mul,abs_of_nonneg hr,mul_add]

theorem taxi_avg_bound (s : Plan) (n : ℕ) (z : Circle) : avg s taxi n z ≤ 2 := by
  induction n generalizing z with
  | zero =>
    rw [avg,taxi]
    linarith [Complex.abs_re_le_norm (z:ℂ),Complex.abs_im_le_norm (z:ℂ),Circle.norm_coe z]
  | succ n ih =>
    rw [avg]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (s.lo n))
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (s.hi n)))).trans (by linarith)

theorem rays (s : Plan) (n : ℕ) (x : Site) (r : ℝ) (hr : 0 ≤ r) (z : Circle) :
    |bill s witnessFee n [x,0] / expansion s n - r*avg s taxi n z| ≤
      2 * ‖embed x - (r:ℂ)*z‖ := by
  induction n generalizing x r z with
  | zero =>
    rw [bill,expansion,div_one,avg,witness_pair,emb0,sub_zero,← tax_scaled r hr z]
    exact tax_lip _ _
  | succ n ih =>
    let v := step (s.m n)
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr (step_ne _)
    have hzz : (↑(‖v‖*r) : ℂ) * (↑(z * dir (s.m n)) : ℂ) = v*((r:ℂ)*z) := by
      simpa [v] using (mapped_pos (s.m n) ((r:ℂ)*z) 0 r z (by simp)).symm
    have hzb : (↑(‖v‖*r) : ℂ) * (↑(z * (dir (s.m n))⁻¹) : ℂ) = conj v*((r:ℂ)*z) := by
      simpa [v] using (mapped_neg (s.m n) ((r:ℂ)*z) 0 r z (by simp)).symm
    have a := ih (plus (s.m n) x) (‖v‖*r) (mul_nonneg hp.le hr) (z * dir (s.m n))
    have b := ih (minus (s.m n) x) (‖v‖*r) (mul_nonneg hp.le hr) (z * (dir (s.m n))⁻¹)
    rw [hzz,emb_plus,← mul_sub,norm_mul] at a
    rw [hzb,emb_minus,← mul_sub,norm_mul,Complex.norm_conj] at b
    have he := mixture_bound (s.lo n) (s.hi n) a b
    have h0 : plus (s.m n) 0 = 0 := by simp [plus,turn]
    have h1 : minus (s.m n) 0 = 0 := by simp [minus,turn]
    simp only [bill,List.map_cons,List.map_nil,h0,h1,expansion,avg]
    rw [← div_div, div_sub' hp.ne', add_div, mul_div_assoc, mul_div_assoc]
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    rw [abs_le] at he ⊢
    simp only [v] at he ⊢
    constructor <;> linarith

theorem standard (s : Plan) (n : ℕ) :
    bill s witnessFee n reference / expansion s n = avg s taxi n 1 := by
  have h := rays s n (1,0) 1 zero_le_one 1
  simpa [emb1,reference,sub_eq_zero] using h

theorem grid_to_circle_pairs {s : Plan}
    (pos : ∀ᶠ n in atTop, 0 < bill s witnessFee n reference)
    (pair : ∀ x : Site, Tendsto (fun n => bill s witnessFee n [x,0] /
        bill s witnessFee n reference) atTop (𝓝 ‖embed x‖)) (z : Circle) :
    Tendsto (fun n => avg s taxi n z - avg s taxi n 1) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let r : ℝ := 11 / ε
  have hr : 0 < r := by unfold r; positivity
  have hre : r * ε = 11 := div_mul_cancel₀ _ hε.ne'
  let y := (r:ℂ) * (z:ℂ)
  let x := readSite y
  have he : ‖embed x - (r:ℂ)*(z:ℂ)‖ ≤ 2 := snap_error y
  have hd : |‖embed x‖ - r| ≤ 2 := by
    have hb := (abs_norm_sub_norm_le (embed x) ((r:ℂ)*(z:ℂ))).trans he
    simpa [norm_mul,abs_of_pos hr] using hb
  have p := pair x
  filter_upwards [pos,Metric.tendsto_nhds.mp p 1 one_pos] with n hn hp
  rw [Real.dist_eq] at hp
  have hn0 : 0 < avg s taxi n 1 := by
    rw [← standard]
    exact div_pos hn (expansion_pos s n)
  have hq := (abs_sub_le _ _ _).trans (add_le_add hp.le hd)
  have ha := mul_le_mul_of_nonneg_right hq hn0.le
  rw [← abs_of_pos hn0, ← abs_mul, sub_mul] at ha
  have hh : (bill s witnessFee n [x,0] / bill s witnessFee n reference) * avg s taxi n 1 =
      bill s witnessFee n [x,0] / expansion s n := by
    rw [← standard, ← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
  rw [hh,abs_of_pos hn0] at ha
  have hm := (rays s n x r hr.le z).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.dist_eq,sub_zero, ← mul_lt_mul_iff_right₀ hr, hre, ← abs_of_pos hr, ← abs_mul,
      mul_sub,abs_lt]
  rw [abs_le] at ha hm
  constructor <;> linarith [taxi_avg_bound s n 1]

theorem necessary {s : Plan} (h : Calibrates s witnessFee) : Dies s 4 :=
  obstruction (grid_to_circle_pairs h.1 (fun x => by
    simpa only [List.map_cons,List.map_nil,emb0,half_pair,dist_zero_right] using h.2 [x,0]))

end Fifth
