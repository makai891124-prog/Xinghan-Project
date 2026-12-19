import Mathlib

namespace Xinghan.Concurrent
open Finset
set_option maxHeartbeats 1200000

/-- Arbitrary sums of periodic real heads. The budget is local to each head. -/
inductive Heads (P : ℕ) : (ℕ → ℝ) → Prop where
  | basic (q : ℕ) (hq : 0 < q) (bound : q ≤ P) (f : ℕ → ℝ)
      (agrees : ∀ x y, Nat.ModEq q x y → f x = f y) : Heads P f
  | add (f g : ℕ → ℝ) (hf : Heads P f) (hg : Heads P g) :
      Heads P (fun x => f x + g x)

theorem weaken {P Q : ℕ} (b : P ≤ Q) {f : ℕ → ℝ} (h : Heads P f) : Heads Q f := by
  induction h with
  | basic q hq u g a => exact Heads.basic q hq (u.trans b) g a
  | add g k _ _ p t => exact Heads.add g k p t

theorem times {P Q : ℕ} {f g : ℕ → ℝ} (hf : Heads P f) (hg : Heads Q g) :
    Heads (P*Q) (fun x => f x * g x) := by
  induction hf with
  | add u v _ _ iu iv =>
    simp only [add_mul]
    exact Heads.add _ _ iu iv
  | basic q hq u f a =>
    induction hg with
    | add g k _ _ p t =>
      simp only [mul_add]
      exact Heads.add _ _ p t
    | basic r hr v g b =>
      refine Heads.basic (q*r) (Nat.mul_pos hq hr) (Nat.mul_le_mul u v) _ ?_
      intro x y hx
      rw [a x y (hx.of_dvd (dvd_mul_right _ _)), b x y (hx.of_dvd (dvd_mul_left _ _))]

theorem collision {P Q : ℕ} (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (b : Nat.lcm q r ≤ P) (c : P ≤ Q)
    (f g : ℕ → ℝ) (a : ∀ x y, Nat.ModEq q x y → f x = f y)
    (d : ∀ x y, Nat.ModEq r x y → g x = g y) (F : ℝ → ℝ → ℝ) :
    Heads Q (fun x => F (f x) (g x)) := by
  refine Heads.basic (Nat.lcm q r) (Nat.lcm_pos hq hr) (b.trans c) _ ?_
  intro x y h
  rw [a x y (h.of_dvd (Nat.dvd_lcm_left _ _)),d x y (h.of_dvd (Nat.dvd_lcm_right _ _))]

variable {α β : Type*}

theorem average_square (s : Finset α) (w f : α → ℝ)
    (hn : ∀ x ∈ s, 0 ≤ w x) (hw : ∑ x ∈ s, w x = 1) :
    (∑ x ∈ s, w x * f x)^2 ≤ ∑ x ∈ s, w x * (f x)^2 := by
  let a := ∑ x ∈ s, w x * f x
  have h : (∑ x ∈ s, (2*a*(w x*f x) - a^2*w x)) ≤ ∑ x ∈ s, w x * (f x)^2 := by
    refine sum_le_sum fun x hx => ?_
    nlinarith [mul_nonneg (hn x hx) (sq_nonneg (f x-a))]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hw] at h
  dsimp [a] at h
  nlinarith

theorem extension (s : Finset α) (t : Finset β)
    (K : α → β → ℝ) (w : α → ℝ) (v f : β → ℝ) (B : ℝ)
    (hn : ∀ x ∈ s, 0 ≤ w x) (hk : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ K x y)
    (hw : ∀ x ∈ s, ∑ y ∈ t, K x y = 1)
    (ht : ∀ y ∈ t, ∑ x ∈ s, w x * K x y = B * v y) :
    (∑ x ∈ s, w x * (∑ y ∈ t, K x y * f y)^2) ≤ B * ∑ y ∈ t, v y * (f y)^2 := by
  apply (sum_le_sum (s := s) (fun x hx =>
    mul_le_mul_of_nonneg_left (average_square _ _ f (hk x hx) (hw x hx)) (hn x hx))).trans_eq
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul,ht y hy]

theorem signed_transfer (z f t y C e : ℝ) (hc : 0 ≤ C) (he : 0 ≤ e)
    (h : z ≤ C) (ht : t^2 = 1) (hy : y = t ∨ y = -t) (ho : y = -t → z ≤ e) :
    z * (f-t)^2 ≤ 2*C*(f-y)^2 + 8*e := by
  rcases hy with u|u
  · rw [u]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f-t)),
      mul_nonneg hc (sq_nonneg (f-t))]
  · have g := ho u
    rw [u]
    have sq : (f-t)^2 ≤ 2*(f- -t)^2 + 8 := by
      nlinarith [sq_nonneg (f+3*t)]
    rcases le_total z 0 with hz | hz
    · exact (mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _)).trans (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left sq hz,
        mul_le_mul_of_nonneg_right h (sq_nonneg (f- -t))]

theorem branch (s : Finset α) (z f y e : α → ℝ) (C t M L : ℝ)
    (hc : 0 ≤ C) (he : ∀ x ∈ s, 0 ≤ e x) (h : ∀ x ∈ s, z x ≤ C)
    (ht : t^2 = 1) (hy : ∀ x ∈ s, y x = t ∨ y x = -t)
    (ho : ∀ x ∈ s, y x = -t → z x ≤ e x)
    (lower : M*L ≤ ∑ x ∈ s, z x * (f x-t)^2) :
    M*L ≤ 2*C*(∑ x ∈ s, (f x-y x)^2) + 8*∑ x ∈ s, e x := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact lower.trans (sum_le_sum fun x hx =>
    signed_transfer _ _ _ _ _ _ hc (he x hx) (h x hx) ht (hy x hx) (ho x hx))

theorem opposite_cost (s : Finset α) (w f : α → ℝ) (t M u v : ℝ)
    (hw : ∑ x ∈ s, w x = 1) (hn : ∀ x ∈ s, 0 ≤ w x)
    (ht : t^2 = 1) (hp : 0 ≤ M)
    (h : M*(∑ x ∈ s, w x*(f x-t)^2) ≤ u)
    (k : M*(∑ x ∈ s, w x*(f x- -t)^2) ≤ v) : 2*M ≤ u+v := by
  refine le_trans ?_ (add_le_add h k)
  rw [← mul_add,←sum_add_distrib,mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc
    (2:ℝ) = ∑ x ∈ s, w x*2 := by rw [←sum_mul,hw,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x)]) (hn x hx)

end Xinghan.Concurrent
