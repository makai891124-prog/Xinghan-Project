import Projected
namespace Xinghan.ContextGate
open Finset
abbrev Axes := Finset ℕ
def front (N x : ℕ) (A : Axes) := A.filter fun p => (x*p)^2 ≤ N
def fit (N x : ℕ) (S : Axes) := (x*∏ p ∈ S, p)^2 ≤ N
def indist (N x : ℕ) (A B : Axes) : Prop :=
  ∀ S, fit N x S → (S ⊆ A ↔ S ⊆ B)

variable {N x y : ℕ} {A B : Axes}

theorem restrict_test (ha : ∀ p ∈ A, 0 < p) {S : Axes} (hs : fit N x S) :
    S ⊆ A ↔ S ⊆ front N x A := by
  refine ⟨fun h p hp => mem_filter.mpr ⟨h hp,?_⟩, fun h => h.trans (filter_subset _ _)⟩
  have sub := singleton_subset_iff.mpr hp
  have hprod := prod_dvd_prod_of_subset {p} S (fun q => q) sub
  simp only [prod_singleton] at hprod
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => ha q (h hq)
  exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left x
    (Nat.le_of_dvd hpos hprod)) 2) hs

theorem iff_front (ha : ∀ p ∈ A, 0 < p) (hb : ∀ p ∈ B, 0 < p) :
    indist N x A B ↔ front N x A = front N x B := by
  constructor
  · intro h
    ext p
    simp only [front,mem_filter]
    by_cases hp : (x*p)^2 ≤ N
    · have hk := h {p} (by simpa [fit] using hp)
      simpa [hp] using hk
    simp [hp]
  intro h S hs
  rw [restrict_test ha hs,restrict_test hb hs,h]

theorem loses (hxy : x ≤ y) (h : indist N x A B) : indist N y A B := by
  intro S hs
  exact h S (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hxy) 2) hs)

theorem join (D : Finset ℕ) (hx : x ∈ D) (lo : ∀ y ∈ D, x ≤ y) :
    (∀ y ∈ D, indist N y A B) ↔ indist N x A B :=
  ⟨fun h => h x hx, fun h y hy => loses (lo y hy) h⟩

theorem continuation (h : indist N x A B) (k : ℕ) (hk : 0 < k) :
    indist N (x*k) A B := loses (Nat.le_mul_of_pos_right x hk) h

theorem strict_example : indist 100 5 {3} {7} ∧ ¬indist 100 2 {3} {7} := by
  have a : ∀ p ∈ ({3}:Axes), 0 < p := by simp
  have b : ∀ p ∈ ({7}:Axes), 0 < p := by simp
  rw [iff_front a b,iff_front a b]
  decide +kernel

section valuation
variable {ι : Type*} [DecidableEq ι]
def modular (v : Finset ι → ℝ) := ∀ A B, v (A ∪ B) + v (A ∩ B) = v A + v B
def stable (v : Finset ι → ℝ) := ∀ S i, i ∉ S → v (insert i S) - v S = v {i} - v ∅

theorem representation (v : Finset ι → ℝ) (h : stable v) (A : Finset ι) :
    v A = v ∅ + ∑ i ∈ A, (v {i} - v ∅) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A ha ih =>
    rw [sum_insert ha]
    linarith [h A i ha]

theorem marginal_iff (v : Finset ι → ℝ) : modular v ↔ stable v := by
  constructor
  · intro h S i hi
    have a : ({i} : Finset ι) ∩ S = ∅ := by ext x; simp; aesop
    have b : ({i} : Finset ι) ∪ S = insert i S := by simp
    have g := h {i} S
    rw [a,b] at g
    linarith
  intro h A B
  rw [representation v h (A ∪ B),representation v h (A ∩ B),
    representation v h A,representation v h B]
  have t : (∑ i ∈ A ∪ B, (v {i} - v ∅)) + (∑ i ∈ A ∩ B, (v {i} - v ∅)) =
      (∑ i ∈ A, (v {i} - v ∅)) + (∑ i ∈ B, (v {i} - v ∅)) := sum_union_inter
  linarith

end valuation
end Xinghan.ContextGate
