import TypicalTrial

/-! Window arguments for the actual raw probability mass. The number of
effective signs is one less than the total raw word length. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

def window (p ε : ℝ) (n : ℕ) := (Finset.univ : Finset (Word (n+1))).filter
  (fun a => |residual p (n+1) a.1 a.2| ≤ ε*((n:ℝ)+1))

variable {p δ ε : ℝ} {n : ℕ}

theorem outside_response (hp : 0 ≤ p) (hP : p ≤ 1) (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset (Word (m+1)), (∀ a ∈ s, a ∉ window p ε m) → mass p s < δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((err p * (1-err p)) / (δ * ε^2)))] with m hm s hs
  have hh : 0 < (m:ℝ)+1 := by positivity
  have e : (err p * (1-err p)) < δ * ε^2 * ((m:ℝ)+1) := by
    rw [mul_comm _ ((m:ℝ)+1)]
    exact (div_lt_iff₀ (by positivity : 0 < δ * ε^2)).mp (hm.trans (lt_add_one _))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (ε*((m:ℝ)+1))^2)
  calc
    mass p s * (ε*((m:ℝ)+1))^2 ≤
        ∑ a ∈ s, fullWeight p p (m+1) a * residual p (m+1) a.1 a.2 ^ 2 := by
      rw [mass,Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro a ha
      have h := hs a ha
      simp only [window,Finset.mem_filter,Finset.mem_univ,true_and,not_le] at h
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
        (weight_nn p p hp hP hp hP _ _ _))
      exact (pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs _)
    _ ≤ ∑ a : Word (m+1), fullWeight p p (m+1) a * residual p (m+1) a.1 a.2 ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun a _ _ => mul_nonneg (mul_nonneg (by norm_num)
        (weight_nn p p hp hP hp hP _ _ _)) (sq_nonneg _)
    _ = (err p * (1-err p)) * ((m:ℝ)+1) := by rw [error_variance];push_cast;ring
    _ < δ * (ε*((m:ℝ)+1))^2 := by
      apply (mul_lt_mul_of_pos_right e hh).trans_eq
      ring

theorem response_window (hp : 0 ≤ p) (hP : p ≤ 1) (hε : 0 < ε) (hd : 0 < δ) (hD : δ < 1) :
    ∀ᶠ m : ℕ in atTop, 1-δ ≤ mass p (window p ε m) ∧
      ∀ s : Finset (Word (m+1)), 1-δ ≤ mass p s → ∃ a ∈ s, a ∈ window p ε m := by
  filter_upwards [outside_response hp hP hε hd,outside_response hp hP hε (sub_pos.mpr hD)]
    with m h₁ h₂
  constructor
  · let s := window p ε m
    have a := h₁ sᶜ (fun _ h => Finset.mem_compl.mp h)
    have e : mass p s + mass p sᶜ = 1 :=
      (Finset.sum_add_sum_compl s (fullWeight p p (m+1))).trans (total_mass p (m+1))
    change 1-δ ≤ mass p s
    linarith
  · intro s hs
    by_contra! e
    exact (h₂ s e).not_ge hs


def bill (P Q v p : ℝ) {n : ℕ} (s : Finset (Word (n+1))) :=
  cap P Q v (s.image (errors p))

theorem window_errors {a : Word n} (h : a ∈ (window p ε n).image (errors p)) :
    |(count a : ℝ)-err p*((n:ℝ)+1)| ≤ ε*((n:ℝ)+1) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
  rw [flags_count]
  simpa only [residual,Nat.cast_add,Nat.cast_one] using (Finset.mem_filter.mp ht).2

theorem chosen_exists (P Q v p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    ∃ t : Finset (Word (m+1)), 1-δ ≤ mass p t ∧
      ∀ s : Finset (Word (m+1)), 1-δ ≤ mass p s → bill P Q v p t ≤ bill P Q v p s := by
  let A := (Finset.univ : Finset (Finset (Word (m+1)))).filter (fun t => 1-δ ≤ mass p t)
  have hn : A.Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [total_mass]; linarith⟩⟩
  obtain ⟨t,ht,e⟩ := A.exists_min_image (bill P Q v p) hn
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun s hs => e s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩

def chosen (P Q v p δ : ℝ) (m : ℕ) := if hd : 0 ≤ δ then
  (chosen_exists P Q v p hd m).choose else (∅ : Finset (Word (m+1)))

def minimum (P Q v p δ : ℝ) (m : ℕ) := bill P Q v p (chosen P Q v p δ m)

theorem minimum_spec (P Q v p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    1-δ ≤ mass p (chosen P Q v p δ m) ∧
    ∀ s : Finset (Word (m+1)), 1-δ ≤ mass p s → minimum P Q v p δ m ≤ bill P Q v p s := by
  rw [minimum,chosen,dite_eq_left hd]
  exact (chosen_exists P Q v p hd m).choose_spec

end Ninth.Typical
