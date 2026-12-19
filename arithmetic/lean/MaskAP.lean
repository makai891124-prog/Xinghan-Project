import MixedGram

namespace Xinghan.MaskAP
open Finset
abbrev Label := Finset ℕ

noncomputable def single (D S : Label) : ℝ :=
  if D ⊆ S then (-1:ℝ)^S.card * (-1:ℝ)^D.card else 0

theorem single_sum (A D : Label) :
    (∑ S ∈ A.powerset, single D S) = if A = D then 1 else 0 := by
  by_cases he : A = D
  · subst D
    rw [ite_eq_left rfl, sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl _))]
    · rw [single, ite_eq_left (Subset.refl _), ← mul_pow]
      simp
    intro S hS hn
    exact ite_eq_right fun h => hn (Subset.antisymm (mem_powerset.mp hS) h)
  rw [ite_eq_right he]
  by_cases hd : D ⊆ A
  · obtain ⟨q,hq,hn⟩ := not_subset.mp (fun hs => he (Subset.antisymm hs hd))
    rw [← insert_erase hq,sum_powerset_insert (notMem_erase q A),← sum_add_distrib]
    refine sum_eq_zero fun S hS => ?_
    have hs : q ∉ S := fun h => notMem_erase q A (mem_powerset.mp hS h)
    have e : D ⊆ insert q S ↔ D ⊆ S := by
      refine ⟨fun h x hx => ?_,fun h => h.trans (subset_insert q S)⟩
      exact (mem_insert.mp (h hx)).resolve_left fun hh => hn (hh ▸ hx)
    simp only [single,e,card_insert_of_notMem hs,pow_succ]
    split <;> ring
  · exact sum_eq_zero fun S hS => ite_eq_right fun h => hd (h.trans (mem_powerset.mp hS))

noncomputable def mob (T : Finset Label) (S : Label) : ℝ := ∑ D ∈ T, single D S

theorem mob_sum (T : Finset Label) (A : Label) :
    ∑ S ∈ A.powerset, mob T S = if A ∈ T then 1 else 0 := by
  unfold mob
  rw [sum_comm]
  simp_rw [single_sum]
  exact sum_ite_eq T A (fun _ => (1:ℝ))

noncomputable def turn (w : ℕ → ℝ) (b : Label → ℝ) (S : Label) : ℝ :=
  (1 - ∑ q ∈ S, w q) * b S - ∑ q ∈ S, w q * b (S.erase q)

theorem turn_sum (w : ℕ → ℝ) (b : Label → ℝ) (A : Label) :
    ∑ S ∈ A.powerset, turn w b S =
      (1 - ∑ q ∈ A, w q) * ∑ S ∈ A.powerset, b S := by
  have component (q) (hq : q ∈ A) :
      (∑ S ∈ A.powerset, if q ∈ S then w q * b (S.erase q) else 0)
      = ∑ S ∈ A.powerset, if q ∉ S then w q * b S else 0 := by
    rw [← insert_erase hq, sum_powerset_insert (notMem_erase q A),
      sum_powerset_insert (notMem_erase q A), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hs : q ∉ S := fun h => notMem_erase q A (mem_powerset.mp hS h)
    simp [hs]
  have e : (∑ S ∈ A.powerset, ∑ q ∈ S, w q * b (S.erase q))
      = ∑ S ∈ A.powerset, (∑ q ∈ A \ S, w q) * b S := by
    calc
      _ = ∑ S ∈ A.powerset, ∑ q ∈ A, if q ∈ S then w q * b (S.erase q) else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hS)]
      _ = ∑ S ∈ A.powerset, ∑ q ∈ A, if q ∉ S then w q * b S else 0 := by
        rw [sum_comm, sum_comm (s:=A.powerset)]
        exact sum_congr rfl component
      _ = _ := by
        refine sum_congr rfl fun S _ => ?_
        have h : A.filter (fun q => q ∉ S) = A \ S := by ext x; simp
        rw [← sum_filter,h,sum_mul]
  unfold turn
  rw [sum_sub_distrib,e,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_sdiff_eq_sub (mem_powerset.mp hS)]
  ring

theorem turn_mob (w : ℕ → ℝ) (T : Finset Label) (A : Label) :
    ∑ S ∈ A.powerset, turn w (mob T) S =
      if A ∈ T then (1 - ∑ q ∈ A, w q) else 0 := by
  rw [turn_sum,mob_sum]
  split <;> ring


noncomputable def cut (w : ℕ → ℝ) (t : ℝ) (b : Label → ℝ) (S : Label) : ℝ :=
  if (∑ q ∈ S, w q) ≤ t then b S else 0

theorem cut_label {w : ℕ → ℝ} {t : ℝ} {A : Label}
    (T : Finset Label) (hp : ∀ i ∈ A, 0 ≤ w i) (ha : ∑ i ∈ A, w i ≤ t) :
    ∑ S ∈ A.powerset, turn w (cut w t (mob T)) S =
      if A ∈ T then (1 - ∑ q ∈ A, w q) else 0 := by
  rw [turn_sum]
  have e : ∑ S ∈ A.powerset, cut w t (mob T) S = ∑ S ∈ A.powerset, mob T S := by
    refine sum_congr rfl fun S hS => ?_
    have hm := sum_le_sum_of_subset_of_nonneg (f:=w) (mem_powerset.mp hS)
      (fun i hi _ => hp i hi)
    exact ite_eq_left (hm.trans ha)
  rw [e,mob_sum]
  split <;> ring

theorem cut_boundary {w : ℕ → ℝ} {t δ : ℝ} {S : Label} {b : Label → ℝ}
    (ha : 1 - δ < ∑ q ∈ S, w q) (ht : t ≤ 1 - δ)
    (hn : turn w (cut w t b) S ≠ 0) :
    ∃ q ∈ S, 1 - δ - t < w q ∧ (∑ r ∈ S.erase q, w r) ≤ t ∧ b (S.erase q) ≠ 0 := by
  by_contra! hc
  have e : (∑ q ∈ S, w q * cut w t b (S.erase q)) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    unfold cut
    split
    · rename_i h
      have hg := sum_erase_add _ w hq
      rw [hc q hq (by linarith only [ha,h,hg]) h,mul_zero]
    · exact mul_zero _
  apply hn
  rw [turn,e,cut,ite_eq_right (not_le.mpr (ht.trans_lt ha)),mul_zero,sub_zero]

noncomputable def count {ι : Type*} (R : Finset ι) (A : ι → Label)
    (h : ι → ℝ) (S : Label) := ∑ i ∈ R, if S ⊆ A i then h i else 0

theorem readout {ι : Type*} (R : Finset ι) (A : ι → Label)
    (h : ι → ℝ) (P : Label) (w : ℕ → ℝ) (b : Label → ℝ)
    (hp : ∀ i ∈ R, A i ⊆ P) :
    ∑ S ∈ P.powerset, turn w b S * count R A h S =
      ∑ i ∈ R, h i * ((1 - ∑ q ∈ A i, w q) * ∑ S ∈ (A i).powerset, b S) := by
  unfold count
  simp_rw [← turn_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he : P.powerset.filter (fun S => S ⊆ A i) = (A i).powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨h.trans (hp i hi),h⟩⟩
  rw [← he, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split <;> ring

theorem signed_tail {ι : Type*} (R : Finset ι) (f : ι → ℝ) (g : ι → Prop)
    [DecidablePred g] {c : ℝ} (ha : 2 * c ≤ ∑ i ∈ R, f i) :
    c ≤ ∑ i ∈ R.filter g, |f i| ∨ c ≤ ∑ i ∈ R.filter (fun i => ¬ g i), f i := by
  have he := sum_filter_add_sum_filter_not R g f
  have hl := sum_le_sum (s:=R.filter g) (fun i _ => le_abs_self (f i))
  by_cases hk : c ≤ ∑ i ∈ R.filter g, |f i|
  · exact Or.inl hk
  · exact Or.inr (by linarith only [ha,he,hl, hk])

end Xinghan.MaskAP
