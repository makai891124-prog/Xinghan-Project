import Preview
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace Ninth.Preview
open Finset
def load (P Q n k : ℕ) := P^k * Q^(n-k)

theorem load_mono (P Q n : ℕ) (hp : Q ≤ P) {k h : ℕ} (kh : k ≤ h) (hn : h ≤ n) :
    load P Q n k ≤ load P Q n h := by
  unfold load
  have he : n-k = (h-k)+(n-h) := by omega
  rw [he,pow_add,← mul_assoc]
  calc
    _ ≤ P^k * P^(h-k) * Q^(n-h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le kh]

theorem split_bound {P Q v n l h : ℕ} (hp : Q ≤ P) (hv : 2 ≤ v)
    (hn : h ≤ n) (s : Finset ℕ) (hs : ∀ k ∈ s, l ≤ k ∧ k ≤ h) :
    ∑ k ∈ s, load P Q n k ≤ load P Q n h * v^(h-l) := by
  have sub : s ⊆ Icc l h := fun k hk => mem_Icc.mpr (hs k hk)
  have cw : s.card ≤ h-l+1 := by
    have hh := card_le_card sub
    rw [Nat.card_Icc] at hh
    omega
  have pow : ∀ d : ℕ, d+1 ≤ v^d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul ih hv
      omega
  calc
    _ ≤ ∑ _k ∈ s, load P Q n h := sum_le_sum (fun k hk => load_mono P Q n hp (hs k hk).2 hn)
    _ = s.card * load P Q n h := by simp
    _ ≤ _ := by rw [mul_comm];exact Nat.mul_le_mul_left _ (cw.trans (pow _))

/-- A complete partition. The winning partition can keep the exact count. -/
def Packed (P Q v n K : ℕ) : Prop :=
  ∃ (F : Finset ℕ) (group : ℕ → Finset ℕ) (l h : ℕ → ℕ),
    (∀ i ∈ F, h i ≤ n ∧ ∀ k ∈ group i, l i ≤ k ∧ k ≤ h i) ∧
    (∀ k ∈ range (n+1), ∃ i ∈ F, k ∈ group i) ∧
    (∑ i ∈ F, load P Q n (h i) * v^(h i-l i)) ≤ K

private theorem union_subadd (F : Finset ℕ) (group : ℕ → Finset ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ F.biUnion group, f k ≤ ∑ i ∈ F, ∑ k ∈ group i, f k := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have e := sum_union_inter (s₁ := group a) (s₂ := F.biUnion group) (f := f)
    omega

theorem packed_iff {P Q v n K : ℕ} (hp : Q ≤ P) (hv : 2 ≤ v) :
    Packed P Q v n K ↔ (∑ k ∈ range (n+1), load P Q n k) ≤ K := by
  constructor
  · rintro ⟨F,group,l,h,hF,hcov,cost⟩
    have sub : range (n+1) ⊆ F.biUnion group :=
      fun k hk => mem_biUnion.mpr (hcov k hk)
    apply le_trans _ cost
    calc
      _ ≤ ∑ k ∈ F.biUnion group, load P Q n k :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
      _ ≤ ∑ i ∈ F, ∑ k ∈ group i, load P Q n k := union_subadd ..
      _ ≤ _ := sum_le_sum fun i hi => split_bound hp hv (hF i hi).1 _ (hF i hi).2
  intro hk
  refine ⟨range (n+1),fun i => {i},id,id,?_,?_,?_⟩
  · simp [Finset.mem_range]
  · exact fun k h => ⟨k,h,mem_singleton_self k⟩
  simpa using hk

end Ninth.Preview
