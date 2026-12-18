import TypicalMass

/-! Fixed proportional count windows eventually leave arbitrarily little mass outside.
Admissible subsets need not be intervals or unions of equal-count classes. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

def mass (p : ℝ) {n : ℕ} (s : Finset (Word n)) := ∑ a ∈ s, fullWeight p p n a

def band (ε : ℝ) (n : ℕ) := (Finset.univ : Finset (Word n)).filter
  (fun a => |dev n a.1 a.2| ≤ ε*((n:ℝ)+1))

theorem total_mass (p : ℝ) (n : ℕ) : mass p (Finset.univ : Finset (Word n)) = 1 := by
  have e := full_mass p p n
  rw [(enumerator n).sum_comp (fullWeight p p n)] at e
  exact e

variable {p δ ε : ℝ} {n : ℕ}

theorem retained_ne (hD : δ < 1) {s : Finset (Word n)} (hs : 1-δ ≤ mass p s) : s.Nonempty := by
  by_contra! e
  rw [e] at hs
  simp [mass] at hs
  linarith

theorem outside_small (hp : 0 < p) (hP : p < 1) (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset (Word m), (∀ a ∈ s, a ∉ band ε m) → mass p s < δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (scale p / (δ * ε^2)))] with m hm s hs
  have hh : 0 < (m:ℝ)+1 := by positivity
  have e : scale p < δ * ε^2 * ((m:ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < δ * ε^2)).mp (hm.trans (lt_add_one _))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (ε*((m:ℝ)+1))^2)
  calc
    mass p s * (ε*((m:ℝ)+1))^2 ≤
        ∑ a ∈ s, fullWeight p p m a * dev m a.1 a.2 ^ 2 := by
      rw [mass,Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro a ha
      have h := hs a ha
      simp only [band,Finset.mem_filter,Finset.mem_univ,true_and,not_le] at h
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
        (weight_nn p p hp.le hP.le hp.le hP.le _ _ _))
      exact (pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs _)
    _ ≤ ∑ a : Word m, fullWeight p p m a * dev m a.1 a.2 ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun a _ _ => mul_nonneg (mul_nonneg (by norm_num)
        (weight_nn p p hp.le hP.le hp.le hP.le _ _ _)) (sq_nonneg _)
    _ ≤ scale p * ((m:ℝ)+1) := second_bound hp hP m
    _ < δ * (ε*((m:ℝ)+1))^2 := by
      apply (mul_lt_mul_of_pos_right e hh).trans_eq
      ring

theorem typical_window (hp : 0 < p) (hP : p < 1) (hε : 0 < ε) (hd : 0 < δ) (hD : δ < 1) :
    ∀ᶠ m : ℕ in atTop, 1-δ ≤ mass p (band ε m) ∧
      ∀ s : Finset (Word m), 1-δ ≤ mass p s → ∃ a ∈ s, a ∈ band ε m := by
  filter_upwards [outside_small hp hP hε hd,outside_small hp hP hε (sub_pos.mpr hD)]
    with m h₁ h₂
  constructor
  · let s := band ε m
    have a := h₁ sᶜ (fun _ h => Finset.mem_compl.mp h)
    have e : mass p s + mass p sᶜ = 1 :=
      (Finset.sum_add_sum_compl s (fullWeight p p m)).trans (total_mass p m)
    change 1-δ ≤ mass p s
    linarith
  · intro s hs
    by_contra! e
    exact (h₂ s e).not_ge hs

end Ninth.Typical

