import SieveStep
namespace Xinghan.SieveGain
open Set
variable {D E : ℝ → ℝ}

theorem gain (h : Delay D E) (e : Delay E D)
    (hd : AntitoneOn D (Icc 1 10)) (he : AntitoneOn E (Icc 1 10)) (init : D 2 = 1)
    {x y : ℝ} (h1 : 2 ≤ x) (h2 : x+1/500 ≤ y) (h3 : y ≤ 9) :
    1/(500*9*72^8) ≤ (1-D y) - (1-D x) := by
  have hh := eight h e hd he init
  have hv := hh.trans (hd (show y ∈ Icc (1:ℝ) 10 from ⟨by linarith,by linarith⟩)
    (show (9:ℝ) ∈ Icc 1 10 by norm_num) h3)
  obtain ⟨t,ht,hg⟩ := interval h h1 (show x < y by linarith) (by linarith)
  have hp := e.pos (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have g : x * (D x - D y) ≥ (1:ℝ)/500 * (1/72^8) := by
    have ha := mul_le_mul (show (1:ℝ)/500 ≤ y-x by linarith) hv
      (by norm_num) (by linarith)
    have hb := mul_nonneg hp (show 0 ≤ y-x by linarith)
    linarith
  have hm := hd (show x ∈ Icc (1:ℝ) 10 from ⟨by linarith,by linarith⟩)
    (show y ∈ Icc (1:ℝ) 10 from ⟨by linarith,by linarith⟩) (by linarith)
  linarith [mul_le_mul_of_nonneg_right (show x ≤ 9 by linarith) (sub_nonneg.mpr hm)]

theorem parameters {t u : ℝ} (ht : t ∈ Icc (0.06785:ℝ) 0.06799)
    (hu : u ∈ Icc (0.04485:ℝ) 0.04499) :
    2 ≤ (0.5-t-u)/u ∧ (0.5-t-u)/u + 1/500 ≤ (0.5001-t-u)/u ∧
    (0.5001-t-u)/u ≤ 9 := by
  have p : 0 < u := by linarith [hu.1]
  constructor
  · rw [le_div_iff₀ p]; linarith [ht.2,hu.2]
  constructor
  · field_simp
    linarith [hu.2]
  · rw [div_le_iff₀ p];linarith [ht.1,hu.1]

theorem pointwise (h : Delay D E) (e : Delay E D)
    (hd : AntitoneOn D (Icc 1 10)) (he : AntitoneOn E (Icc 1 10)) (init : D 2 = 1)
    {t u : ℝ} (ht : t ∈ Icc (0.06785:ℝ) 0.06799)
    (hu : u ∈ Icc (0.04485:ℝ) 0.04499) :
    4000/(500*9*72^8) ≤
      ((1-D ((0.5001-t-u)/u)) - (1-D ((0.5-t-u)/u))) / u^2 / t := by
  obtain ⟨ha,hb,hc⟩ := parameters ht hu
  have hw := gain h e hd he init ha hb hc
  have hp : 0 < t := by linarith [ht.1]
  have hq : 0 < u := by linarith [hu.1]
  rw [le_div_iff₀ hp,le_div_iff₀ (by positivity : 0 < u^2)]
  have hd' := pow_le_pow_left₀ hq.le (show u ≤ 1/20 by linarith [hu.2]) 2
  have hf := mul_le_mul (show t ≤ 1/10 by linarith [ht.2]) hd' (sq_nonneg u) (by norm_num)
  linarith only [hw,hf]

theorem margin {G loss : ℝ}
    (hg : (0.06799-0.06785)*(0.04499-0.04485)*(4000/(500*9*72^8)) ≤ G)
    (hl : loss ≤ 270 * (1/10^26)) : 1/10^23 ≤ G-loss := by
  linarith

end Xinghan.SieveGain
