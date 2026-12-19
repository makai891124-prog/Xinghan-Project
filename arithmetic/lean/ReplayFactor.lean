import Mathlib
namespace Xinghan.Replay
open Finset

noncomputable def localTerm (z q : ℝ) := ((q-1)/(q-2))*(1-z/q)⁻¹

theorem ratio (z q : ℝ) (hq : 3 ≤ q) (hz : z ≤ 1) :
    localTerm z q / q = (q-1)/((q-2)*(q-z)) := by
  have hq' : 0 < q := by linarith
  have ht : 0 < q-2 := by linarith
  have hm : 0 < q-z := by linarith
  unfold localTerm
  rw [one_sub_div hq'.ne']
  field_simp

theorem bracket {z q : ℝ} (hq : 3 ≤ q) (hz : z ≤ 1) (hn : 0 ≤ z) :
    1 ≤ localTerm z q ∧ localTerm z q ≤ q := by
  have hp : 0 < q := by linarith
  have hi : 0 < (q-2)*(q-z) :=
    mul_pos (by linarith) (by linarith)
  have hr := ratio z q hq hz
  constructor
  · apply (div_le_div_iff_of_pos_right hp).mp
    rw [hr,div_le_div_iff₀ hp hi]
    nlinarith [mul_nonneg (show 0 ≤ q-2 by linarith) hn]
  · apply (div_le_one hp).mp
    rw [hr,div_le_one hi]
    nlinarith [mul_nonneg (show 0 ≤ q-2 by linarith) (show 0 ≤ 1-z by linarith)]

theorem at_three (z : ℝ) (hz : z ≤ 1) : localTerm z 3 = 3 ↔ z = 1 := by
  have hh := ratio z 3 le_rfl hz
  have ha : 0 < (3-2:ℝ)*(3-z) := by nlinarith
  rw [div_eq_iff (by norm_num : (3:ℝ) ≠ 0)] at hh
  rw [hh]
  constructor
  · intro h
    have hb : 0 < 3-z := by linarith
    field_simp at h
    linarith
  · rintro rfl
    norm_num

theorem retained {z : ℝ} (hn : 0 ≤ z) (hz : z ≤ 1) {S T : Finset ℕ}
    (h : S ⊆ T) (hp : ∀ p ∈ T, 3 ≤ p) :
    ∏ p ∈ T, localTerm z p / p ≤ ∏ p ∈ S, localTerm z p / p := by
  have hq (p : ℕ) (ha : p ∈ T) : (3:ℝ) ≤ p := by exact_mod_cast hp p ha
  have h₁ (p : ℕ) (ha : p ∈ T) : 0 ≤ localTerm z p / p :=
    div_nonneg (zero_le_one.trans (bracket (hq p ha) hz hn).1) (Nat.cast_nonneg _)
  have h₂ (p : ℕ) (ha : p ∈ T) : localTerm z p / p ≤ 1 :=
    (div_le_one (by linarith [hq p ha] : 0 < (p:ℝ))).mpr (bracket (hq p ha) hz hn).2
  rw [← prod_sdiff h]
  apply mul_le_of_le_one_left (prod_nonneg (fun p hps => h₁ p (h hps)))
  suffices aux : ∀ U : Finset ℕ, U ⊆ T → ∏ p ∈ U, localTerm z p / p ≤ 1 from aux _ sdiff_subset
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    intro sub
    have hs : U ⊆ T := (subset_insert _ _).trans sub
    rw [prod_insert ha]
    exact (mul_le_of_le_one_left (prod_nonneg (fun p ht => h₁ p (hs ht)))
      (h₂ a (sub (mem_insert_self _ _)))).trans (ih hs)

theorem repeat_one {p z : ℝ} (hp : 3 ≤ p) (hz : z ≤ 1) :
    (1 - z/p) * localTerm z p = (p-1)/(p-2) := by
  have ha : 0 < 1 - z/p := sub_pos.mpr ((div_lt_one (by linarith : 0 < p)).mpr (by linarith))
  unfold localTerm
  rw [mul_left_comm, mul_inv_cancel₀ ha.ne',mul_one]

theorem repeated_product {z : ℝ} {T : Finset ℕ} (h : ∀ p ∈ T, 3 ≤ p) (hz : z ≤ 1) :
    (∏ p ∈ T, (1-z/(p:ℝ))) * (∏ p ∈ T, localTerm z p) =
       ∏ p ∈ T, ((p:ℝ)-1)/(p-2) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun p hp => repeat_one (by exact_mod_cast h p hp) hz
end Xinghan.Replay
