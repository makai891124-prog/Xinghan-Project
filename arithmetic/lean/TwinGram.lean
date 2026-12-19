import Mathlib

namespace Xinghan.Twin
open Finset

variable {A I J D : Type*}

noncomputable def dot (s : Finset I) (u v : I → ℝ) := ∑ i ∈ s, u i * v i

theorem dot_sq (s : Finset I) (u v : I → ℝ) :
    dot s u v ^ 2 ≤ dot s u u * dot s v v := by
  simpa only [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq s u v

theorem dot_nonneg (s : Finset I) (u : I → ℝ) : 0 ≤ dot s u u :=
  sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem contract (b : Finset A) (s : Finset I) (u : A → I → ℝ) (w : I → ℝ) :
    (∑ a ∈ b, dot s (u a) w)^2 ≤
      (∑ a ∈ b, ∑ a' ∈ b, dot s (u a) (u a')) * dot s w w := by
  let v : I → ℝ := fun i => ∑ a ∈ b, u a i
  have l (z : I → ℝ) : dot s v z = ∑ a ∈ b, dot s (u a) z := by
    simp only [dot,v,sum_mul]
    rw [sum_comm]
  have r (a : A) : dot s (u a) v = ∑ a' ∈ b, dot s (u a) (u a') := by
    simp only [dot,v,mul_sum]
    rw [sum_comm]
  have h := dot_sq s v w
  simp only [l,r] at h
  exact h

noncomputable def squareFeatures (u : A → D → I → ℝ) (a : A) (t : D × I × I) :=
    u a t.1 t.2.1 * u a t.1 t.2.2

noncomputable def kernel (d : Finset D) (s : Finset I) (u : A → D → I → ℝ)
    (a a' : A) := ∑ x ∈ d, dot s (u a x) (u a' x) ^ 2

theorem kernel_repr (d : Finset D) (s : Finset I) (u : A → D → I → ℝ)
    (a a' : A) : dot (d ×ˢ s ×ˢ s) (squareFeatures u a) (squareFeatures u a') =
      kernel d s u a a' := by
  simp only [dot,squareFeatures,kernel,sum_product,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem kernel_nn (d : Finset D) (s : Finset I) (u : A → D → I → ℝ)
    (a a' : A) : 0 ≤ kernel d s u a a' := sum_nonneg fun _ _ => sq_nonneg _

theorem first_test (b : Finset A) (d : Finset D) (s : Finset I)
    (u : A → D → I → ℝ) (w : D × I × I → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ a ∈ b, L ≤ dot (d ×ˢ s ×ˢ s) (squareFeatures u a) w) :
    ((b.card : ℝ)*L)^2 ≤
      (∑ a ∈ b, ∑ a' ∈ b, kernel d s u a a') * dot (d ×ˢ s ×ˢ s) w w := by
  have hi := contract b (d ×ˢ s ×ˢ s) (squareFeatures u) w
  simp only [kernel_repr] at hi
  have ht : (b.card : ℝ)*L ≤ ∑ a ∈ b, dot (d ×ˢ s ×ˢ s) (squareFeatures u a) w := by
    simpa [nsmul_eq_mul] using (sum_le_sum h)
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans hi

theorem schur_test (b : Finset A) (t : Finset I) (s : Finset J)
    (u : A → I → ℝ) (v : A → J → ℝ) (w : J → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hk : ∀ m ∈ b, ∀ n ∈ b, 0 ≤ dot t (u m) (u n))
    (h : ∀ n ∈ b, a ≤ dot s (v n) w) :
    a^2 * (∑ m ∈ b, ∑ n ∈ b, dot t (u m) (u n)) ≤
      (∑ m ∈ b, ∑ n ∈ b, dot t (u m) (u n) * dot s (v m) (v n)) * dot s w w := by
  let z : A → ℝ := fun n => dot s (v n) w
  have h1 (i : I) :
      (∑ m ∈ b, ∑ n ∈ b, u m i * u n i * (z m * z n)) ≤
        (∑ m ∈ b, ∑ n ∈ b, u m i * u n i * dot s (v m) (v n)) * dot s w w := by
    let y : A → J → ℝ := fun n j => u n i * v n j
    have h₂ (n : A) : dot s (y n) w = u n i * z n := by
      simp only [y,z,dot,mul_sum,mul_assoc]
    have h₃ (m n : A) : dot s (y m) (y n) = u m i * u n i * dot s (v m) (v n) := by
      simp only [dot,y,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h' := contract b s y w
    simp only [h₂,h₃] at h'
    refine le_trans (le_of_eq ?_) h'
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have swap (f : A → A → ℝ) :
      ∑ m ∈ b, ∑ n ∈ b, dot t (u m) (u n) * f m n =
        ∑ i ∈ t, ∑ m ∈ b, ∑ n ∈ b, u m i * u n i * f m n := by
    simp only [dot,sum_mul]
    rw [sum_comm (s:=t)]
    exact sum_congr rfl fun m _ => sum_comm
  calc
    _ ≤ ∑ m ∈ b, ∑ n ∈ b, dot t (u m) (u n) * (z m * z n) := by
      simp only [mul_sum]
      refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
      rw [mul_comm, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h m hm) (h n hn) ha (ha.trans (h m hm))) (hk m hm n hn)
    _ ≤ _ := by
      rw [swap,swap (fun m n => dot s (v m) (v n)), sum_mul]
      exact sum_le_sum fun i _ => h1 i

end Xinghan.Twin
