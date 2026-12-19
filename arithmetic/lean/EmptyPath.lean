import Mathlib

namespace Xinghan.EmptyPath
open Finset
set_option maxHeartbeats 500000

/-- A loss on a row is charged to a read prime.  No independence of
the queries or of their answers is assumed. -/
theorem loss {X Q : Type*} (s : Finset X) (t : Finset Q)
    (f : X → ℝ) (hit : X → Q → ℝ) (cost : Q → ℝ)
    (h : ∀ x ∈ s, 1 - f x ≤ ∑ q ∈ t, hit x q * cost q) :
    (s.card : ℝ) - ∑ x ∈ s, f x ≤ ∑ q ∈ t, (∑ x ∈ s, hit x q) * cost q := by
  have k := sum_le_sum h
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at k
  rw [sum_comm] at k
  simpa only [sum_mul] using k

theorem lower {X : Type*} (s : Finset X) (f : X → ℝ) (d : ℝ)
    (h : (s.card : ℝ) - ∑ x ∈ s, f x ≤ d) :
    (s.card : ℝ) - 2*d ≤ ∑ x ∈ s, (f x)^2 := by
  have k : ∑ x ∈ s, (2*f x - 1) ≤ ∑ x ∈ s, (f x)^2 :=
    sum_le_sum (fun i _ => by nlinarith [sq_nonneg (f i - 1)])
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at k
  linarith

theorem charge {Q : Type*} (t : Finset Q) (a b : Q → ℝ) (B T : ℝ)
    (ha : ∀ q ∈ t, 0 ≤ a q) (hb : ∀ q ∈ t, b q ≤ T)
    (hT : 0 ≤ T) (hB : ∑ q ∈ t, a q ≤ B) :
    ∑ q ∈ t, b q * a q ≤ T * B := by
  calc
    _ ≤ ∑ q ∈ t, T * a q := sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hb i hi) (ha i hi))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hB hT

/-- The empty branch records only the union, so re-reading is free. -/
inductive Reads {X Q : Type*} (obs : X → Q → Bool) (e : X) :
    Finset Q → (X → ℝ) → Prop
  | stop (a : ℝ) : Reads obs e ∅ (fun _ => a)
  | ask [DecidableEq Q] {s f} (q : Q) (g : X → ℝ) (h : Reads obs e s f) :
      Reads obs e (insert q s) (fun x => if obs x q = obs e q then f x else g x)

theorem locked {X Q : Type*} {obs : X → Q → Bool} {e x : X} {s : Finset Q}
    {f : X → ℝ} (h : Reads obs e s f) (a : ∀ q ∈ s, obs x q = obs e q) :
    f x = f e := by
  induction h with
  | stop => rfl
  | ask q g _ ih =>
    simp only [a q (mem_insert_self _ _), ↓reduceIte]
    exact ih (fun u hu => a _ (mem_insert_of_mem hu))

theorem deviation {X Q : Type*} {obs : X → Q → Bool} {e x : X} {s : Finset Q}
    {f : X → ℝ} (h : Reads obs e s f) (a : f e = 1) (b : 0 ≤ f x) :
    1 - f x ≤ ∑ q ∈ s, if obs x q = obs e q then (0:ℝ) else 1 := by
  by_cases he : ∀ q ∈ s, obs x q = obs e q
  · rw [locked h he,a,sub_self]
    exact sum_nonneg (fun _ _ => by split <;> norm_num)
  push Not at he
  obtain ⟨q,hq,hn⟩ := he
  have h1 := single_le_sum (f := fun u => if obs x u = obs e u then (0:ℝ) else 1)
    (fun _ _ => by split <;> norm_num) hq
  simp only [hn, ↓reduceIte] at h1
  linarith
theorem pointwise {X : Type*} (s : Finset X) (f e : X → ℝ)
    (h : ∀ i ∈ s, f i ≤ e i) :
    ∑ i ∈ s, (1 - f i)^2 ≥ (s.card : ℝ) - 2*∑ i ∈ s, e i := by
  apply lower s (fun i => 1 - f i)
  have k := sum_le_sum h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith
end Xinghan.EmptyPath
