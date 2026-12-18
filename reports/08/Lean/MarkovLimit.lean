import MarkovPaths
import MarkovBoundary
import MarkovDecay

open Filter Topology Fourth Sixth Fifth
open scoped ComplexConjugate
noncomputable section
namespace Seventh

def Nonresonant (z w : ℂ) : Prop := ∀ k : ℕ, 0 < k → z^k ≠ w^k
def MixingChain (p q : ℝ) : Prop := p < 1 ∧ q < 1 ∧ 0 < p+q

theorem mode_criterion {p q : ℝ} {z w : ℂ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    AllModes p q z w ↔ Nonresonant z w ∧ MixingChain p q := by
  refine ⟨fun h => ⟨no_collision hz h,boundary hp hP hq hQ hz hw h⟩,?_⟩
  rintro ⟨hne,h₁,h₂,h₃⟩ k hk
  exact signal_decay hp h₁ hq h₂ h₃ (by simp [hz]) (by simp [hw]) (hne k hk)

def posPhase (m : ℕ) := (Fifth.dir m : ℂ)^2
def negPhase (m : ℕ) := (↑((Fifth.dir m)⁻¹) : ℂ)^2

theorem square_phases (m : ℕ) :
    Nonresonant (posPhase m) (negPhase m) ↔ 2 ≤ m := by
  constructor
  · intro h
    by_contra hm
    apply h 2 (by decide)
    rw [posPhase,negPhase,← pow_mul,← pow_mul,Circle.coe_inv_eq_conj]
    change (step m / (‖step m‖ : ℂ))^4 = (conj (step m / (‖step m‖ : ℂ)))^4
    rw [map_div₀,Complex.conj_ofReal,div_pow,div_pow]
    suffices step m ^ 4 = (conj (step m))^4 by rw [this]
    rcases show m = 0 ∨ m = 1 by omega with h | h <;>
      subst m <;> apply Complex.ext <;> norm_num [step,pow_succ]
  · intro hm k hk he
    rw [posPhase,negPhase,← pow_mul,← pow_mul,← Circle.coe_pow,← Circle.coe_pow,inv_pow] at he
    have he' := Circle.coe_injective he
    apply Fourth.no_resonance hm (Fifth.step_ne m) (2*k) (by omega)
    change (Fifth.dir m) ^ (2 * (2*k)) = 1
    rw [two_mul (2*k),pow_add]
    exact mul_eq_one_iff_eq_inv.mpr he'

variable (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)

theorem markov_modes :
    EvenDies (paths m p q hp hP hq hQ) ↔ 2 ≤ m ∧ MixingChain p q := by
  have h : EvenDies (paths m p q hp hP hq hQ) ↔ AllModes p q (posPhase m) (negPhase m) := by
    simp only [EvenDies,AllModes,posPhase,negPhase,paths_coeff,pow_mul]
  rw [h,mode_criterion hp hP hq hQ (by simp [posPhase]) (by simp [negPhase]),square_phases]

/-- Arbitrary measurable collections of binary tests, fully asymmetric chain. -/
theorem markov_limit :
    Sixth.AllBinary (paths m p q hp hP hq hQ) ↔
      2 ≤ m ∧ p < 1 ∧ q < 1 ∧ 0 < p+q :=
  (history_exact _).trans (markov_modes m p q hp hP hq hQ)

theorem markov_closure :
    Sixth.Universal (paths m p q hp hP hq hQ) ↔
      2 ≤ m ∧ p < 1 ∧ q < 1 ∧ 0 < p+q :=
  (history_closure _).trans (markov_modes m p q hp hP hq hQ)

theorem markov_meter :
    Pairs (paths m p q hp hP hq hQ) gateFee ↔
      2 ≤ m ∧ p < 1 ∧ q < 1 ∧ 0 < p+q :=
  (single_meter _).symm.trans (markov_limit m p q hp hP hq hQ)

/-- Section 26 of report six, including both endpoint obstructions. -/
theorem symmetric_limit (hm : 2 ≤ m) :
    Sixth.AllBinary (paths m p p hp hP hp hP) ↔ 0 < p ∧ p < 1 := by
  rw [markov_limit]
  constructor
  · rintro ⟨_,h,_,h'⟩
    exact ⟨by linarith,h⟩
  · rintro ⟨h,h'⟩
    exact ⟨hm,h',h',by linarith⟩

end Seventh
