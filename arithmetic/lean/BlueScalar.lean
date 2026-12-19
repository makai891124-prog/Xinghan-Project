import FlatWitness
namespace Xinghan.Blue.Four
open Finset Parity

/-- The index blocks have sizes 1,2,3,2. Nominal prime scales are
N^(3/47), N^(6/47), N^(9/47), N^(12/47) respectively.
No equality of weights within a block is assumed. -/
def row : Fin 27 → Finset (Fin 8) :=
  ![{0,5},
    {0,6},
    {0,7},
    {1,2},
    {1,5},
    {2,5},
    {0,5,6},
    {0,5,7},
    {0,6,7},
    {1,2,6},
    {1,2,7},
    {1,4,5},
    {1,4,6},
    {1,5,6},
    {1,5,7},
    {1,6,7},
    {2,3,4},
    {2,3,5},
    {2,3,7},
    {2,4,7},
    {2,5,6},
    {2,5,7},
    {2,6,7},
    {3,4,5},
    {3,4,7},
    {3,5,7},
    {4,5,6}]

def sign : Fin 27 → ℤ :=
  ![-6,3,3,-3,3,3,3,3,-6,1,2,1,-1,-1,-3,1,1,1,-2,-1,-3,-1,2,-2,1,1,1]

theorem total : ∑ i, sign i = 1 := by decide +kernel
theorem expense : ∑ i, |sign i| = 59 := by decide +kernel
theorem power : ∑ i, (sign i)^2 = 181 := by decide +kernel

theorem size : ∀ i, (row i).card ≤ 3 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Doubled indices include singleton moments. -/
theorem cheap_pair : ∀ x y : Fin 8, ({x,y} : Finset (Fin 8)) ≠ {6,7} →
    (∑ i : Fin 27, if x ∈ row i ∧ y ∈ row i then sign i else 0) = 0 := by
  decide +kernel

theorem low (T : Finset (Fin 8)) (ht : T.Nonempty)
    (h : T.card ≤ 2) (hn : T ≠ {6,7}) :
    (∑ i : Fin 27, if T ⊆ row i then sign i else 0) = 0 := by
  have h₀ := card_pos.mpr ht
  have hh : ∃ x y, T = {x,y} := by
    rcases eq_or_lt_of_le h with he|hl
    · obtain ⟨x,y,_,e⟩ := card_eq_two.mp he
      exact ⟨x,y,e⟩
    obtain ⟨x,e⟩ := card_eq_one.mp (show T.card = 1 by omega)
    exact ⟨x,x,by rw [e]; simp⟩
  obtain ⟨x,y,rfl⟩ := hh
  simpa only [insert_subset_iff,singleton_subset_iff] using cheap_pair x y hn

def fits (N : ℕ) (x : Fin 8 → ℕ) : Prop :=
  Function.Injective x ∧ N < (x 6 * x 7)^2 ∧
    ∀ i, (row i).card = 3 → N < (∏ q ∈ (row i).image x, q)^2

variable {N j : ℕ} {x : Fin 8 → ℕ}

theorem cancel (hf : fits N x) {B : Pattern} (hb : B ∈ cheap N (activeRows N j)) :
    (∑ i, if B ⊆ (row i).image x then sign i else 0) = 0 := by
  by_cases hh : ∃ i, B ⊆ (row i).image x
  · obtain ⟨i,hi⟩ := hh
    let T := (univ : Finset (Fin 8)).filter (fun k => x k ∈ B)
    have hT : T.image x = B := by
      ext p
      refine mem_image.trans ⟨fun ⟨k,hk,e⟩ => e ▸ (mem_filter.mp hk).2, fun hp => ?_⟩
      obtain ⟨k,_,e⟩ := mem_image.mp (hi hp)
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
    have left (u : Fin 27) : B ⊆ (row u).image x ↔ T ⊆ row u := by
      rw [← hT]
      exact image_subset_image_iff hf.1
    have hs := (left i).mp hi
    have hp : T.Nonempty := by
      rw [← image_nonempty (f:=x),hT]
      exact (mem_filter.mp (mem_filter.mp hb).1).2.1
    have hl : T.card ≤ 2 := by
      by_contra! h
      have hc := size i
      have he : T = row i := eq_of_subset_of_card_le hs (by omega)
      have hv := card_le_card hs
      apply (hf.2.2 i (by omega)).not_ge
      rw [← he,hT]
      exact (mem_filter.mp hb).2
    have hn : T ≠ {6,7} := by
      intro e
      have hsmall := (mem_filter.mp hb).2
      rw [← hT,e] at hsmall
      apply hf.2.1.not_ge
      simpa [hf.1.eq_iff] using hsmall
    simp_rw [left]
    exact low T hp hl hn
  · push Not at hh
    simp [hh]

end Xinghan.Blue.Four
