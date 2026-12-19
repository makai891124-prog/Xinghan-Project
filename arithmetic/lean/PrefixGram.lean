import Mathlib

namespace Xinghan.PrefixGram

open Finset

variable {ι κ α β : Type*}

def quad (I : Finset ι) (B : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, B i j * (u i * u j)

def gram (J : Finset κ) (F : ι → κ → ℝ) (w : κ → ℝ) (i j : ι) : ℝ :=
  ∑ n ∈ J, w n * (F i n * F j n)

theorem gram_eq (I : Finset ι) (J : Finset κ) (F : ι → κ → ℝ)
    (u : ι → ℝ) (w : κ → ℝ) :
    quad I (gram J F w) u = ∑ n ∈ J, w n * (∑ i ∈ I, u i * F i n)^2 := by
  unfold quad gram
  simp only [sq, mul_sum, sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem gram_twist (I : Finset ι) (J : Finset κ) (F : ι → κ → ℝ)
    (u : ι → ℝ) (w : κ → ℝ) (hw : ∀ n ∈ J, w n ≤ 1) :
    quad I (gram J F w) u ≤ quad I (gram J F (fun _ => 1)) u := by
  rw [gram_eq, gram_eq]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hw n hn) (sq_nonneg _)

theorem quad_rows (I : Finset ι) (B : ι → ι → ℝ)
    (hsym : ∀ i j, B i j = B j i) (S : ℝ)
    (hrows : ∀ i ∈ I, ∑ j ∈ I, |B i j| ≤ S)
    (u : ι → ℝ) : quad I B u ≤ S * ∑ i ∈ I, u i ^ 2 := by
  have h : 2 * quad I B u ≤
      ∑ i ∈ I, ∑ j ∈ I, (|B i j| * u i ^ 2 + |B j i| * u j ^ 2) := by
    simp only [quad, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← hsym i j]
    have g := le_abs_self (B i j * (u i * u j))
    rw [abs_mul, abs_mul] at g
    have y := mul_nonneg (abs_nonneg (B i j)) (sq_nonneg (|u i| - |u j|))
    rw [sub_sq, sq_abs, sq_abs] at y
    linarith only [g,y]
  simp only [sum_add_distrib] at h
  have hsymm : (∑ i ∈ I, ∑ j ∈ I, |B j i| * u j ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, |B i j| * u i ^ 2 := by rw [sum_comm]
  rw [hsymm] at h
  have hmul : (∑ i ∈ I, ∑ j ∈ I, |B i j| * u i ^ 2) ≤ S * ∑ i ∈ I, u i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrows i hi) (sq_nonneg _)
  linarith only [h,hmul]

theorem quad_hs (I : Finset ι) (B : ι → ι → ℝ) (u : ι → ℝ)
    (s : ℝ) (hs : 0 ≤ s)
    (h : ∑ i ∈ I, ∑ j ∈ I, (B i j)^2 ≤ s^2) :
    quad I B u ≤ s * ∑ i ∈ I, (u i)^2 := by
  have t := sum_mul_sq_le_sq_mul_sq (I ×ˢ I)
    (fun ij => B ij.1 ij.2) (fun ij => u ij.1 * u ij.2)
  simp only [sum_product, mul_pow, ← mul_sum, ← sum_mul] at t
  have bound : (quad I B u)^2 ≤ (s * ∑ i ∈ I, (u i)^2)^2 := by
    rw [mul_pow, sq (∑ i ∈ I, (u i)^2)]
    exact t.trans (mul_le_mul_of_nonneg_right h (by positivity))
  exact le_of_sq_le_sq bound (by positivity)

theorem quad_sum (I : Finset ι) (J : Finset κ)
    (B : κ → ι → ι → ℝ) (u : ι → ℝ) :
    quad I (fun i j => ∑ n ∈ J, B n i j) u =
      ∑ n ∈ J, quad I (B n) u := by
  simp only [quad, sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]

theorem selector_op (I : Finset ι) (J : Finset κ) (F : ι → κ → ℝ)
    (low : Finset α) (high : Finset β)
    (tw : α → κ → ℝ) (htw : ∀ a ∈ low, ∀ n ∈ J, tw a n ≤ 1)
    (B : β → ι → ι → ℝ) (s : β → ℝ)
    (hs : ∀ b ∈ high, 0 ≤ s b)
    (hh : ∀ b ∈ high, ∑ i ∈ I, ∑ j ∈ I, (B b i j)^2 ≤ (s b)^2)
    (S : ℝ) (hbound : ∀ u : ι → ℝ, quad I (gram J F (fun _ => 1)) u ≤ S * ∑ i ∈ I, (u i)^2)
    (d : ℝ) (w : κ → ℝ)
    (hsel : ∀ i ∈ I, ∀ j ∈ I, d * gram J F w i j =
        (∑ a ∈ low, gram J F (tw a) i j) + ∑ b ∈ high, B b i j)
    (u : ι → ℝ) :
    d * quad I (gram J F w) u ≤
      (low.card * S + ∑ b ∈ high, s b) * ∑ i ∈ I, (u i)^2 := by
  have he : d * quad I (gram J F w) u =
        (∑ a ∈ low, quad I (gram J F (tw a)) u) + ∑ b ∈ high, quad I (B b) u := by
    rw [← quad_sum I low (fun a => gram J F (tw a)), ← quad_sum]
    simp only [quad, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hsel i hi j hj, add_mul]
  rw [he, add_mul, sum_mul]
  apply add_le_add
  · have t := hbound u
    apply le_trans (sum_le_sum fun a ha => (gram_twist I J F u (tw a) (htw a ha)).trans t)
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  · exact sum_le_sum fun b hb => quad_hs I (B b) u (s b) (hs b hb) (hh b hb)

theorem dual_prefix (I : Finset ι) (J : Finset κ)
    (F : ι → κ → ℝ) (w ψ : κ → ℝ)
    (hψ : ∀ n ∈ J, w n * ψ n = ψ n)
    (hw : ∀ n ∈ J, (w n)^2 = w n)
    (d : ℝ) (hd : 0 ≤ d) (S : ℝ) (hs : 0 ≤ S)
    (hg : ∀ u : ι → ℝ, d * quad I (gram J F w) u ≤ S * ∑ i ∈ I, (u i)^2) :
    d * (∑ i ∈ I, (∑ n ∈ J, F i n * ψ n)^2) ≤ S * ∑ n ∈ J, (ψ n)^2 := by
  let u := fun i => ∑ n ∈ J, F i n * ψ n
  change d * (∑ i ∈ I, (u i)^2) ≤ _
  have hdbl : (∑ i ∈ I, (u i)^2) =
      ∑ n ∈ J, (w n * ∑ i ∈ I, u i * F i n) * ψ n := by
    conv_rhs =>
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sq]
    conv_lhs => rhs; unfold u
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mul_right_comm (w n), hψ n hn, mul_comm (ψ n), mul_assoc]
  have h := sum_mul_sq_le_sq_mul_sq J
      (fun n => w n * ∑ i ∈ I, u i * F i n) ψ
  rw [← hdbl] at h
  have e : (∑ n ∈ J, (w n * ∑ i ∈ I, u i * F i n)^2) =
      quad I (gram J F w) u := by
    rw [gram_eq]
    refine sum_congr rfl fun n hn => ?_
    rw [mul_pow, hw n hn]
  rw [e] at h
  have p : 0 < ∑ i ∈ I, (u i)^2 ∨ (∑ i ∈ I, (u i)^2) = 0 :=
    (le_iff_lt_or_eq.mp (by positivity : 0 ≤ ∑ i ∈ I, (u i)^2)).imp_right Eq.symm
  rcases p with hp|hp
  · apply le_of_mul_le_mul_right _ hp
    have z := mul_le_mul_of_nonneg_left h hd
    have q := mul_le_mul_of_nonneg_right (hg u) (by positivity : 0 ≤ ∑ n ∈ J, (ψ n)^2)
    linarith only [z,q]
  · rw [hp, mul_zero]
    positivity

theorem many_pairs [DecidableEq ι] (I : Finset ι) (B : ι → ι → ℝ)
    (S H t : ℝ) (hb : ∀ i ∈ I, ∀ j ∈ I, (B i j)^2 ≤ H^2)
    (hs : S^2 ≤ ∑ i ∈ I, ∑ j ∈ I, (B i j)^2) :
    S^2 - I.card * H^2 - (I.card : ℝ)^2 * t^2 ≤
      (∑ i ∈ I, ((I.filter fun j => i ≠ j ∧ t^2 < (B i j)^2).card : ℝ)) * H^2 := by
  classical
  have p (i : ι) (hi : i ∈ I) :
      ∑ j ∈ I, (B i j)^2 ≤ H^2 + (I.card : ℝ) * t^2 +
        ((I.filter fun j => i ≠ j ∧ t^2 < (B i j)^2).card : ℝ) * H^2 := by
    calc
      _ ≤ ∑ j ∈ I, ((if i = j then H^2 else 0) + t^2 +
        (if i ≠ j ∧ t^2 < (B i j)^2 then H^2 else 0)) := by
          refine sum_le_sum fun j hj => ?_
          by_cases hij : i = j
          · rw [ite_eq_left hij]
            simp [hij]
            linarith only [hb j hj j hj, sq_nonneg t]
          · rw [ite_eq_right hij]
            by_cases h : t^2 < (B i j)^2
            · rw [ite_eq_left ⟨hij,h⟩]
              linarith only [hb i hi j hj, sq_nonneg t]
            · rw [ite_eq_right (fun e => h e.2)]
              linarith only [h]
      _ = _ := by
            simp only [sum_add_distrib, ← sum_filter]
            have h : (I.filter fun j => i = j) = {i} := by
              ext j
              simp only [mem_filter, mem_singleton]
              constructor
              · intro e; exact e.2.symm
              · rintro rfl; exact ⟨hi,rfl⟩
            rw [h, sum_singleton]
            simp only [sum_const, nsmul_eq_mul]
  have h := hs.trans (sum_le_sum p)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at h
  linarith only [h]

theorem collision (I : Finset ι) (B : ι → ι → ℝ) (u : ι → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hl : s * ∑ i ∈ I, (u i)^2 < quad I B u) :
    s^2 ≤ ∑ i ∈ I, ∑ j ∈ I, (B i j)^2 := by
  by_contra! h
  exact (not_le.mpr hl) (quad_hs I B u s hs h.le)

end Xinghan.PrefixGram

#print axioms Xinghan.PrefixGram.gram_twist
#print axioms Xinghan.PrefixGram.quad_rows
#print axioms Xinghan.PrefixGram.quad_hs
#print axioms Xinghan.PrefixGram.selector_op
#print axioms Xinghan.PrefixGram.dual_prefix
#print axioms Xinghan.PrefixGram.collision
#print axioms Xinghan.PrefixGram.many_pairs
