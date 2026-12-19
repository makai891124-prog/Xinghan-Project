import Mathlib

namespace Xinghan.Price
variable {a b c : ℕ}

theorem divides (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b * Nat.lcm a c ∣ Nat.lcm a b * Nat.lcm b c := by
  have u := (Nat.lcm_pos ha hc).ne'
  have v := (Nat.lcm_pos ha hb).ne'
  have w := (Nat.lcm_pos hb hc).ne'
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hb.ne' u) (mul_ne_zero v w),
      Nat.factorization_mul hb.ne' u,Nat.factorization_mul v w,
      Nat.factorization_lcm ha.ne' hc.ne',Nat.factorization_lcm ha.ne' hb.ne',
      Nat.factorization_lcm hb.ne' hc.ne']
  intro p
  change b.factorization p + max (a.factorization p) (c.factorization p) ≤
      max (a.factorization p) (b.factorization p) + max (b.factorization p) (c.factorization p)
  omega

theorem tight (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b * Nat.lcm a c = Nat.lcm a b * Nat.lcm b c ↔
    Nat.gcd a c ∣ b ∧ b ∣ Nat.lcm a c := by
  have u := (Nat.lcm_pos ha hc).ne'
  have v := (Nat.lcm_pos ha hb).ne'
  have w := (Nat.lcm_pos hb hc).ne'
  have g := (Nat.gcd_pos_of_pos_left c ha).ne'
  rw [show b * Nat.lcm a c = Nat.lcm a b * Nat.lcm b c ↔
      Nat.lcm a b * Nat.lcm b c ∣ b * Nat.lcm a c from
        ⟨fun e => e ▸ dvd_refl _,Nat.dvd_antisymm (divides ha hb hc)⟩,
      ← Nat.factorization_le_iff_dvd (mul_ne_zero v w) (mul_ne_zero hb.ne' u),
      ← Nat.factorization_le_iff_dvd g hb.ne', ← Nat.factorization_le_iff_dvd hb.ne' u,
      Nat.factorization_mul hb.ne' u,Nat.factorization_mul v w,
      Nat.factorization_lcm ha.ne' hc.ne',Nat.factorization_lcm ha.ne' hb.ne',
      Nat.factorization_lcm hb.ne' hc.ne',Nat.factorization_gcd ha.ne' hc.ne']
  change (∀ p, max (a.factorization p) (b.factorization p) + max (b.factorization p) (c.factorization p) ≤
      b.factorization p + max (a.factorization p) (c.factorization p)) ↔
    (∀ p, min (a.factorization p) (c.factorization p) ≤ b.factorization p) ∧
    (∀ p, b.factorization p ≤ max (a.factorization p) (c.factorization p))
  rw [← forall_and]
  exact forall_congr' (fun p => by omega)

/-- Symmetrized conditional cost in nats. Switching to bits scales every
length by the same positive constant. -/
noncomputable def span (a b : ℕ) : ℝ :=
  2*Real.log (Nat.lcm a b) - Real.log a - Real.log b

theorem detour (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    span a b + span b c - span a c =
      2 * (Real.log (↑(Nat.lcm a b * Nat.lcm b c : ℕ)) -
           Real.log (↑(b * Nat.lcm a c : ℕ))) := by
  have u := Nat.lcm_pos ha hc
  have v := Nat.lcm_pos ha hb
  have w := Nat.lcm_pos hb hc
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),span,span,span]
  ring

theorem triangle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    span a c ≤ span a b + span b c := by
  have h := Nat.mul_pos hb (Nat.lcm_pos ha hc)
  have he := Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos ha hb) (Nat.lcm_pos hb hc)) (divides ha hb hc)
  rw [← sub_nonneg,detour ha hb hc]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast he)))

theorem geodesic (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    span a b + span b c = span a c ↔ Nat.gcd a c ∣ b ∧ b ∣ Nat.lcm a c := by
  have h := Nat.mul_pos hb (Nat.lcm_pos ha hc)
  have k := Nat.mul_pos (Nat.lcm_pos ha hb) (Nat.lcm_pos hb hc)
  rw [← sub_eq_zero,detour ha hb hc,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
      sub_eq_zero,← tight ha hb hc]
  constructor
  · intro e
    have he := Real.log_injOn_pos (show (↑(Nat.lcm a b * Nat.lcm b c : ℕ) : ℝ) ∈ Set.Ioi 0 by
      rw [Set.mem_Ioi];exact_mod_cast k) (show (↑(b * Nat.lcm a c : ℕ) : ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi];exact_mod_cast h) e
    exact_mod_cast he.symm
  · intro e
    rw [e]
end Xinghan.Price
