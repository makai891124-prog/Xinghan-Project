import MarkovDecay

/-!
Angular tests for three nonsquare two-branch models. The mean here uses the
original Markov probabilities. Equality with the length-weighted mean is
immediate for the equal-length examples, not for the unequal one.
-/

open Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Seventh.Hex

def τ : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
def α : ℂ := 2 + τ
def β : ℂ := 3 - τ
def γ : ℂ := 2 - τ
def δ : ℂ := 2 + (2*τ-1)
def η : ℂ := 2 - (2*τ-1)

def phase (x : ℂ) : ℂ := x / (‖x‖ : ℂ)

theorem phase_norm {x : ℂ} (hx : x ≠ 0) : ‖phase x‖ = 1 := by simp [phase,hx]

def traceSq (x y : ℂ) : ℝ := 4 * (x * conj y).re ^ 2 / (‖x‖^2 * ‖y‖^2) - 2

private theorem trace_unit {z : ℂ} (hz : ‖z‖ = 1) :
    z^2 + (conj z)^2 = ((4*z.re^2 - 2 : ℝ) : ℂ) := by
  have hs := Complex.sq_norm z
  rw [hz,one_pow,Complex.normSq_apply] at hs
  apply Complex.ext <;> simp [pow_two] <;> nlinarith

theorem trace_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (phase x * conj (phase y))^2 + (conj (phase x * conj (phase y)))^2 =
      (traceSq x y : ℂ) := by
  have hz : ‖phase x * conj (phase y)‖ = 1 := by simp [phase_norm hx,phase_norm hy]
  rw [trace_unit hz,phase,phase,map_div₀,Complex.conj_ofReal,div_mul_div_comm,
    ← Complex.ofReal_mul,Complex.div_ofReal_re,traceSq]
  simp only [div_pow,mul_pow,mul_div_assoc]

def Separate (x y : ℂ) : Prop := ∀ k : ℕ, 0 < k → phase x ^ k ≠ phase y ^ k

theorem trace_test {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (a : ℤ) (r : ℚ) (he : traceSq x y = r) (ha : (a:ℝ) < r) (hb : (r:ℝ) < a + 1) :
    Separate x y := by
  intro k hk h
  let z := phase x * conj (phase y)
  have hz : z^k = 1 := by
    rw [show z = phase x * conj (phase y) from rfl,mul_pow,h,← map_pow,Complex.mul_conj,
      ← Complex.sq_norm, norm_pow, phase_norm hy, one_pow, one_pow,Complex.ofReal_one]
  have hi (v : ℂ) (hv : v^k = 1) : IsIntegral ℤ v := by
    apply IsIntegral.of_pow hk
    rw [hv]
    exact isIntegral_one
  have hc : (conj z)^k = 1 := by rw [← map_pow,hz,map_one]
  have hit : IsIntegral ℤ (z^2+(conj z)^2) := ((hi z hz).pow 2).add ((hi _ hc).pow 2)
  have ht : z^2+(conj z)^2 = ((r:ℝ):ℂ) := (trace_eq hx hy).trans (by rw [he])
  rw [ht] at hit
  obtain ⟨b,hb'⟩ := hit.mem_range_ratCast_iff.mp ⟨r,by push_cast; rfl⟩
  have hbr : (b:ℝ) = r := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact hb'
  rw [← hbr] at ha hb
  have h1 : a < b := by exact_mod_cast ha
  have h2 : b < a + 1 := by exact_mod_cast hb
  omega

theorem lengths :
    ‖α‖^2 = 7 ∧ ‖β‖^2 = 7 ∧ ‖γ‖^2 = 3 ∧ ‖δ‖^2 = 7 ∧ ‖η‖^2 = 7 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  repeat' apply And.intro
  all_goals norm_num [Complex.sq_norm,Complex.normSq_apply,α,β,γ,δ,η,τ]; nlinarith

theorem traces : traceSq α β = 23/49 ∧ traceSq α γ = -2/7 ∧ traceSq δ η = -94/49 := by
  obtain ⟨a,b,c,d,e⟩ := lengths
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : (α * conj β).re = 11/2 := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    norm_num [α,β,τ]
    nlinarith
  have h₂ : (α * conj γ).re = 3 := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    norm_num [α,γ,τ]
    nlinarith
  have h₃ : (δ * conj η).re = 1 := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    norm_num [δ,η,τ]
    nlinarith
  norm_num [traceSq,a,b,c,d,e,h₁,h₂,h₃]

theorem nonzero : α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0 ∧ η ≠ 0 := by
  obtain ⟨a,b,c,d,e⟩ := lengths
  repeat' constructor
  all_goals intro h; simp [h] at *

theorem hex_separation : Separate α β ∧ Separate α γ ∧ Separate δ η := by
  obtain ⟨a,b,c,d,e⟩ := nonzero
  obtain ⟨u,v,w⟩ := traces
  refine ⟨trace_test a b 0 (23/49) ?_ ?_ ?_,trace_test a c (-1) (-2/7) ?_ ?_ ?_,
    trace_test d e (-2) (-94/49) ?_ ?_ ?_⟩ <;> norm_num [u,v,w]

def AngleMix (p q : ℝ) (x y : ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (signal p q (phase x ^ k) (phase y ^ k)) atTop (𝓝 0)

theorem hex_angle_mix {p q : ℝ} (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1)
    (hs : 0 < p + q) : AngleMix p q α β ∧ AngleMix p q α γ ∧ AngleMix p q δ η := by
  have h {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Separate x y) : AngleMix p q x y := by
    intro k hk
    exact signal_decay hp hP hq hQ hs
      (by rw [norm_pow,phase_norm hx,one_pow]) (by rw [norm_pow,phase_norm hy,one_pow]) (hxy k hk)
  obtain ⟨a,b,c,d,e⟩ := nonzero
  obtain ⟨u,v,w⟩ := hex_separation
  exact ⟨h a b u,h a c v,h d e w⟩

end Seventh.Hex
