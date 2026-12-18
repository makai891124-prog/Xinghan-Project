import FreeMix
import HistoryLimit
open Sixth (probe)

open MeasureTheory Filter Topology Fourth
open Mixing (circleProb)
noncomputable section
namespace Eighth

def character (k : ℕ) (z : Circle) : ℂ := (↑(z⁻¹) : ℂ)^k
def moment (k : ℕ) (f : Circle → ℝ) : ℂ :=
  ∫ z, (f z : ℂ) * character k z ∂circleProb

variable (k : ℕ)

private lemma char_cont : Continuous (character k) := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact (hc.comp continuous_inv).pow k

private lemma char_integrable {f : Circle → ℝ} (hf : Continuous f) :
    Integrable (fun z => (f z : ℂ) * character k z) circleProb :=
  ((Complex.continuous_ofReal.comp hf).mul (char_cont k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem moment_shift (f : Circle → ℝ) (w : Circle) :
    moment k (fun z => f (z*w)) = (w : ℂ)^k * moment k f := by
  unfold moment
  rw [← integral_mul_left_eq_self (μ := circleProb)
    (fun z => (f (z*w) : ℂ) * character k z) w⁻¹, ← integral_const_mul]
  congr 1
  funext z
  rw [mul_comm w⁻¹, inv_mul_cancel_right]
  simp only [character, mul_inv, inv_inv, Circle.coe_mul, mul_pow]
  ring

private lemma moment_const (hk : 0 < k) (a : ℝ) : moment k (fun _ => a) = 0 := by
  have h := fourier_add_half_inv_index (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
    zero_lt_one (0 : AddCircle (1 : ℝ))
  rw [zero_add,fourier_eval_zero,fourier_apply,AddCircle.toCircle_zsmul,zpow_natCast,
    Circle.coe_pow] at h
  obtain ⟨w,hw⟩ : ∃ w : Circle, (w : ℂ)^k = -1 := ⟨_,h⟩
  have he := moment_shift k (fun _ => a) w
  rw [hw,neg_one_mul] at he
  linear_combination he / 2

private lemma moment_sub {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    moment k (fun z => f z - g z) = moment k f - moment k g := by
  simp only [moment, Complex.ofReal_sub, sub_mul]
  exact integral_sub (char_integrable k hf) (char_integrable k hg)

private lemma avg_cont (b : Batch) {f : Circle → ℝ} (hf : Continuous f) :
    Continuous (b.avg f) := by
  unfold Batch.avg
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (hf.comp (continuous_id.mul continuous_const)))

theorem moment_avg (b : Batch) {f : Circle → ℝ} (hf : Continuous f) :
    moment k (b.avg f) = b.coeff k * moment k f := by
  have hi (i : Fin b.size) :
      Integrable (fun z : Circle => (b.q i : ℂ) * ((f (z*b.u i) : ℂ) * character k z)) circleProb :=
    (char_integrable k (f := fun z => f (z*b.u i))
      (hf.comp (continuous_id.mul continuous_const))).const_mul _
  unfold Batch.coeff
  rw [Finset.sum_mul]
  simp only [mul_assoc, ← moment_shift]
  simp only [moment,Batch.avg,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

private lemma probe_cts : Continuous probe := by
  exact (Complex.continuous_re.comp continuous_subtype_val).abs.add
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val).abs)

private lemma probe_bd (b : Batch) (z : Circle) : |b.avg probe z| ≤ 3 := by
  refine avg_bound b (fun w => ?_) z
  have hr := Complex.abs_re_le_norm (w : ℂ)
  have hi := Complex.abs_im_le_norm (w : ℂ)
  rw [Circle.norm_coe] at hr hi
  rw [probe,abs_of_nonneg (by positivity)]
  linarith

theorem recover_moment {s : ℕ → Batch}
    (h : ∀ z : Circle, Tendsto (fun n => (s n).avg probe z - (s n).avg probe 1) atTop (𝓝 0))
    (hk : 0 < k) (hne : moment k probe ≠ 0) :
    Tendsto (fun n => (s n).coeff k) atTop (𝓝 0) := by
  let d (n : ℕ) (z : Circle) := (s n).avg probe z - (s n).avg probe 1
  have hd (n : ℕ) : Continuous (d n) := (avg_cont (s n) probe_cts).sub continuous_const
  have ht : Tendsto (fun n => moment k (d n)) atTop (𝓝 0) := by
    have hi := tendsto_integral_of_dominated_convergence
      (μ := circleProb) (F := fun n z => (d n z : ℂ) * character k z) (f := fun _ => (0 : ℂ))
      (fun _ => (6 : ℝ)) (fun n => (char_integrable k (hd n)).aestronglyMeasurable)
      (integrable_const 6)
    have hb (n : ℕ) (z : Circle) : ‖(d n z : ℂ) * character k z‖ ≤ 6 := by
      simp only [character,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Circle.norm_coe,
        one_pow,mul_one,d]
      exact (abs_sub _ _).trans
        ((add_le_add (probe_bd (s n) z) (probe_bd (s n) 1)).trans (by norm_num))
    have hl (z : Circle) : Tendsto (fun n => (d n z : ℂ) * character k z) atTop (𝓝 0) := by
      simpa only [d,Complex.ofReal_zero, zero_mul] using (h z).ofReal.mul_const (character k z)
    simpa only [moment,integral_zero] using
      hi (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hl)
  have hm (n : ℕ) : moment k (d n) = (s n).coeff k * moment k probe := by
    unfold d
    rw [moment_sub k (avg_cont (s n) probe_cts) (continuous_const (y := (s n).avg probe 1)),
      moment_const k hk, sub_zero, moment_avg k (s n) probe_cts]
  simpa only [hm,mul_div_cancel_right₀ _ hne,zero_div] using ht.div_const (moment k probe)

end Eighth
