import EdgeStep
import Tilted
import BalancePoint

/-! Exact criterion for the length-biased modes. The first sign is fair and
the denominator is the mean length, including the first letter. -/
open Filter Topology Seventh
noncomputable section
namespace Eighth
variable {p q r s : ℝ} {z w : ℂ}

theorem paid_absorbing (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : PaidModes 1 q r s z w) :
    s*q=r ∧ q<1 := by
  have hn := paid_separate zero_le_one le_rfl hq hQ hr hs hz h
  have ex : ∃ k : ℕ, 0 < k ∧ (r:ℂ)*z^k+s*w^k-2*(s*w^k*q) ≠ 0 := by
    by_contra! he
    have h₁ := he 1 one_pos
    have h₂ := he 2 (by decide)
    simp only [pow_one] at h₁
    have hz' : z ≠ 0 := by intro e; simp [e] at hz
    have hzw : z ≠ w := by simpa only [pow_one] using hn 1 one_pos
    have hd : (r:ℂ)*z*(z-w) = 0 := by linear_combination h₂-w*h₁
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hz') (sub_ne_zero.mpr hzw) hd
  obtain ⟨k,hk,h₁⟩ := ex
  refine edge_balance hq hQ hr hs (by simp [hz]) (by simp [hw]) (h k hk) h₁ ?_
  intro e
  have eq := sub_eq_zero.mp e
  have he : s=r := by
    simpa [norm_mul,norm_pow,hz,hw,abs_of_pos hs,abs_of_pos hr] using congrArg norm eq
  subst s
  exact hn k hk (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0) eq.symm)

theorem paid_iff (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    PaidModes p q r s z w ↔ (∀ k : ℕ, 0 < k → z^k ≠ w^k) ∧ Good p q r s := by
  constructor
  · intro h
    refine ⟨paid_separate hp hP hq hQ hr hs hz h,?_⟩
    rcases hP.eq_or_lt with h₁|h₁
    · subst p
      obtain ⟨he,hq'⟩ := paid_absorbing hq hQ hr hs hz hw h
      exact Or.inr (Or.inl ⟨rfl,hq',he⟩)
    rcases hQ.eq_or_lt with h₂|h₂
    · subst q
      have hs' : PaidModes 1 p s r w z := by
        intro k hk
        simp only [swap_signal p 1]
        exact h k hk
      obtain ⟨he,hp'⟩ := paid_absorbing hp hP hs hr hw hz hs'
      exact Or.inr (Or.inr ⟨rfl,hp',he⟩)
    refine Or.inl ⟨h₁,h₂,?_⟩
    by_contra! he
    have ep : p=0 := by linarith
    have eq : q=0 := by linarith
    rw [ep,eq] at h
    exact paid_no_alternation hr hs hz hw h
  · rintro ⟨hn,hg⟩ k hk
    have hz' : ‖z^k‖ = 1 := by simp [hz]
    have hw' : ‖w^k‖ = 1 := by simp [hw]
    rcases hg with ⟨h₁,h₂,h₃⟩ | ⟨rfl,h₂,he⟩ | ⟨rfl,h₁,he⟩
    · exact tilted_mix hp h₁ hq h₂ h₃ hr hs hz' hw' (hn k hk)
    · exact critical_mix hr (by nlinarith) he hz' hw' (hn k hk)
    · exact critical_swap hs (by nlinarith) he hz' hw' (hn k hk)

end Eighth
