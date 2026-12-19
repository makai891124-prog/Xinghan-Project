import Arithmetic
import Mathlib

namespace Xinghan.ReuseTensor
open Directional Finset
set_option maxHeartbeats 1200000

theorem cancellation (a b : Counts) :
    value a = value b ↔ ∃ i j : ℕ, appendC a (i,i) = appendC b (j,j) := by
  rw [merge_iff]
  constructor
  · intro h
    exact ⟨b.2,a.2,Prod.ext h (Nat.add_comm _ _)⟩
  · rintro ⟨i,j,h⟩
    simp only [appendC,Prod.mk.injEq] at h
    omega

theorem onto (n : ℤ) : ∃ a : Counts, value a = n := by
  exact ⟨(n.toNat,(-n).toNat),by simp [value]⟩

theorem well_defined {a b u v : Counts} (ha : value a = value b) (hu : value u = value v) :
    value (appendC a u) = value (appendC b v) ∧ value (pairC a u) = value (pairC b v) := by
  simp only [value_add, value_mul, ha, hu, and_self]

theorem repeated_key (S T X : Finset ℕ) :
    S ⊆ X ∧ T ⊆ X ↔ S ∪ T ⊆ X := union_subset_iff.symm

theorem resolve (U A S D : Finset ℕ) (h : A ∩ U = S) (hd : D ⊆ U)
    (hc : S.card = D.card) : D ⊆ A ↔ D = S := by
  constructor
  · intro hda
    exact eq_of_subset_of_card_le (h ▸ subset_inter hda hd : D ⊆ S) hc.le
  · rintro rfl
    rw [← h]
    exact inter_subset_left

noncomputable def bit (D A : Finset ℕ) : ℝ := if D ⊆ A then 1 else 0

theorem shared_index (U : Finset ℕ) (m : ℕ) (A : Finset ℕ → Finset ℕ)
    (ha : ∀ S ∈ U.powersetCard m, A S ∩ U = S)
    (w : Finset ℕ → ℝ) (i j k : Finset ℕ)
    (hi : i ∈ U.powersetCard m) (hj : j ∈ U.powersetCard m) (hk : k ∈ U.powersetCard m) :
    (∑ S ∈ U.powersetCard m, w S * bit i (A S) * bit j (A S) * bit k (A S)) =
      if i = j ∧ i = k then w i else 0 := by
  have eq (x : Finset ℕ) (hx : x ∈ U.powersetCard m) (s : Finset ℕ)
      (hs : s ∈ U.powersetCard m) : bit x (A s) = if x = s then 1 else 0 := by
    simp only [bit,resolve U (A s) s x (ha s hs) (mem_powersetCard.mp hx).1
        ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp hx).2.symm)]
  rw [sum_eq_single_of_mem i hi]
  · rw [eq i hi i hi,eq j hj i hi,eq k hk i hi]
    by_cases h : i = j <;> by_cases g : i = k <;> simp [h, g, eq_comm]
  · intro s hs hn
    rw [eq i hi s hs,ite_eq_right (Ne.symm hn)]
    ring

variable {α : Type*}
theorem diagonal_error (s : Finset α) (f : α → ℝ) :
    ∑ i ∈ s, (1 - (1-f i))^2 = ∑ i ∈ s, f i^2 := by
  simp only [sub_sub_cancel]

theorem no_hidden_gain (s : Finset α) (f g : α → ℝ) :
    ∑ x ∈ s, (f x)^2 ≤ ∑ x ∈ s, ((f x)^2+(g x)^2) := by
  exact sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)

theorem cubebound (s : Finset α) (F Y : α → ℝ) (k h : ℝ)
    (pos : 0 < k) (dot : ∑ x ∈ s, F x * Y x = h)
    (norm : ∑ x ∈ s, Y x ^ 2 = k*h) :
    (∑ x ∈ s, F x ^ 2) = h/k + ∑ x ∈ s, (F x - Y x/k)^2 := by
  have r : ∑ x ∈ s, (F x - Y x/k)^2 =
      ∑ x ∈ s, (F x ^ 2 - 2 * (F x * Y x)/k + Y x ^ 2/k^2) :=
    sum_congr rfl fun x _ => by ring
  rw [r,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,← sum_div,dot,norm]
  field_simp
  ring

end Xinghan.ReuseTensor

