import Mathlib

namespace Xinghan.ParallelRead
open Finset
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A local supply counts a maximal number of exact answers or
the maximal unsigned excess of one sign over the other, before normalization. -/
inductive Report : (ι → ℕ) → ℕ → Prop where
  | stop (x : ι → ℕ) (r : ℕ) (h : r ≤ ∏ i, x i) : Report x r
  | step (x : ι → ℕ) (i : ι) (b : ℕ) (u v : Fin b → ℕ)
      (budget : ∑ j, u j ≤ x i)
      (child : ∀ j, Report (Function.update x i (u j)) (v j)) :
      Report x (∑ j, v j)

theorem capacity {x : ι → ℕ} {r : ℕ} (h : Report x r) : r ≤ ∏ i, x i := by
  induction h with
  | stop _ _ hs => exact hs
  | step x i b u v hb _ ih =>
    have h := Finset.sum_le_sum (s := univ) (fun j _ => ih j)
    simp_rw [prod_update_of_mem (mem_univ i)] at h
    rw [← sum_mul] at h
    have e := prod_update_of_mem (mem_univ i) x (x i)
    rw [Function.update_eq_self] at e
    exact h.trans ((Nat.mul_le_mul_right _ hb).trans e.ge)

theorem power_bound {m t r : ℕ} (h : Report (fun _ : Fin m => t) r) :
    r ≤ t ^ m := by
  simpa using capacity h

theorem parity (w : ι → Bool → ℤ) :
    |∑ a : ι → Bool, ∏ i, w i (a i)| = ∏ i, |w i false + w i true| := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) w, Finset.abs_prod]
  simp [add_comm]

omit [DecidableEq ι] in
theorem joint (w : ι → Bool → ℕ) (a : ι → Bool) :
    (∏ i, w i (a i)) ≤ ∏ i, max (w i false) (w i true) := by
  apply prod_le_prod
  intro i _
  cases a i
  · exact le_max_left _ _
  · exact le_max_right _ _

omit [Fintype ι] [DecidableEq ι] in
theorem postprocess {A B C D : Type} (obs : A → B) (post : (ι → C) → D)
    (head : ι → B → C) (x y : A) (h : obs x = obs y) :
    post (fun i => head i (obs x)) = post (fun i => head i (obs y)) := by
  rw [h]

theorem retained {A B C : Type} (obs : A → B) (post : B → C)
    (g : C → B) (h : Function.LeftInverse g post) (x y : A) :
    post (obs x) = post (obs y) ↔ obs x = obs y := h.injective.eq_iff

theorem scale (m a b c e : ℕ) (u : Fin m → ℕ)
    (h : ∀ i, c ≤ a * u i + b * e) :
    m*c ≤ a * ∑ i, u i + m*(b*e) := by
  have h' := sum_le_sum (s := univ) (fun i _ => h i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,← mul_sum] using h'

theorem duplicate (x : Bool) : (x ^^ x) = false := by cases x <;> rfl

theorem truncate (M e low high : ℕ)
    (halt : low + 2*e ≤ M) (ht : low + high ≤ M) :
    2*low + high ≤ 2*(M-e) := by omega

omit [Fintype ι] [DecidableEq ι] in
theorem discount {s : Finset ι} (m k : ℕ) (u r : ι → ℕ)
    (h : ∀ i ∈ s, u i ≤ k) :
    2^(m-k) * (∑ i ∈ s, r i) ≤ ∑ i ∈ s, 2^(m-u i) * r i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (h i hi) m))

theorem global_bound {m k M e : ℕ} (s : Finset ι)
    (u r : ι → ℕ) (h : ∀ i ∈ s, u i ≤ k)
    (ht : Report (fun _ : Fin m => 2*(M-e)) (∑ i ∈ s, 2^(m-u i) * r i)) :
    2^(m-k) * (∑ i ∈ s, r i) ≤ (2*(M-e))^m :=
  (discount m k u r h).trans (power_bound ht)

end Xinghan.ParallelRead