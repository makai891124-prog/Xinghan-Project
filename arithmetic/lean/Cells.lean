import Conjectures.Goldbach.Hpz68aOverlap

namespace Xinghan.Cells
open Finset
set_option maxHeartbeats 900000
def period (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
def cell (P A : Finset ℕ) (r : ℕ → ℕ) :=
  (Finset.range (period P)).filter fun x => ∀ p ∈ A, x % p = r p % p

theorem overlap (P A B : Finset ℕ) (r s : ℕ → ℕ)
    (h : ∀ p ∈ P, Nat.Prime p) (a : A ⊆ P) (b : B ⊆ P)
    (w : ∀ p ∈ A ∩ B, r p % p = s p % p) :
    (cell P A r ∩ cell P B s).card = period (P \ (A ∪ B)) := by
  have k := Conjectures.Goldbach.Hpz68aOverlap P A B r s h a b
  dsimp only at k
  rw [ite_eq_left w] at k
  exact k

theorem count (P A : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ p ∈ P, Nat.Prime p) (a : A ⊆ P) :
    (cell P A r).card = period (P \ A) := by
  simpa using overlap P A A r r h a a (fun _ _ => rfl)

theorem multiply (P A : Finset ℕ) (a : A ⊆ P) :
    period (P \ A) * period A = period P := by
  exact prod_sdiff a

theorem factor (P A B : Finset ℕ) (r s : ℕ → ℕ)
    (h : ∀ p ∈ P, Nat.Prime p) (a : A ⊆ P) (b : B ⊆ P) (d : Disjoint A B) :
    (cell P A r ∩ cell P B s).card * period P =
      (cell P A r).card * (cell P B s).card := by
  have emp : A ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp d
  rw [overlap P A B r s h a b (by simp [emp]),count P A r h a,count P B s h b]
  have eq : P \ B = (P \ (A ∪ B)) ∪ A := by
    ext x
    simp only [mem_sdiff,mem_union]
    have : x ∈ A → x ∉ B := fun hx => disjoint_left.mp d hx
    have hx : x ∈ A → x ∈ P := @a x
    tauto
  have dj : Disjoint (P \ (A ∪ B)) A := by
    exact disjoint_left.mpr fun x hx hxa => (mem_sdiff.mp hx).2 (mem_union_left B hxa)
  have pp : period (P \ B) = period (P \ (A ∪ B)) * period A := by
    rw [eq]
    exact prod_union dj
  rw [pp,← multiply P A a]
  ring

theorem clash (P A B : Finset ℕ) (r s : ℕ → ℕ)
    (h : ∀ p ∈ P, Nat.Prime p) (a : A ⊆ P) (b : B ⊆ P)
    (w : ∃ p ∈ A ∩ B, r p % p ≠ s p % p) :
    Disjoint (cell P A r) (cell P B s) := by
  have k := Conjectures.Goldbach.Hpz68aOverlap P A B r s h a b
  dsimp only at k
  have no : ¬ ∀ p ∈ A ∩ B, r p % p = s p % p := by
    obtain ⟨p,hp,hne⟩ := w
    exact fun f => hne (f p hp)
  rw [ite_eq_right no] at k
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp k)
end Xinghan.Cells

