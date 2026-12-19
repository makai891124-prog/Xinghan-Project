import FlatWitness
namespace Xinghan.Nine
open Finset Parity

/-- Indices a,b,b',c,x are 0,1,2,3,4. An added bridge prime is
only used in the counting argument and does not enter this identity. -/
def row : Fin 9 → Finset (Fin 5) :=
  ![{0,1,4},{0,2,4},{1,2,4},{0,3,4},{0,1},{0,2},{1,2},{0,3},{4}]

def sign : Fin 9 → ℤ := ![1,1,-1,-2,-1,-1,1,2,1]

theorem total : ∑ i, sign i = 1 := by decide +kernel
theorem expense : ∑ i, |sign i| = 11 := by decide +kernel
theorem power : ∑ i, (sign i)^2 = 15 := by decide +kernel

theorem size : ∀ i, (row i).card ≤ 3 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Doubled indices include singleton moments. -/
theorem cheap_pair : ∀ x y : Fin 5, ({x,y} : Finset (Fin 5)) ≠ {3,4} →
    (∑ i : Fin 9, if x ∈ row i ∧ y ∈ row i then sign i else 0) = 0 := by
  decide +kernel

theorem low (T : Finset (Fin 5)) (ht : T.Nonempty)
    (h : T.card ≤ 2) (hn : T ≠ {3,4}) :
    (∑ i : Fin 9, if T ⊆ row i then sign i else 0) = 0 := by
  have h₀ := card_pos.mpr ht
  have hh : ∃ x y, T = {x,y} := by
    rcases eq_or_lt_of_le h with he|hl
    · obtain ⟨x,y,_,e⟩ := card_eq_two.mp he
      exact ⟨x,y,e⟩
    obtain ⟨x,e⟩ := card_eq_one.mp (show T.card = 1 by omega)
    exact ⟨x,x,by rw [e]; simp⟩
  obtain ⟨x,y,rfl⟩ := hh
  simpa only [insert_subset_iff,singleton_subset_iff] using cheap_pair x y hn

def fits (N : ℕ) (x : Fin 5 → ℕ) : Prop :=
  Function.Injective x ∧ N < (x 3 * x 4)^2 ∧
    ∀ i, (row i).card = 3 → N < (∏ q ∈ (row i).image x, q)^2

variable {N j : ℕ} {x : Fin 5 → ℕ}

theorem cancel (hf : fits N x) {B : Pattern} (hb : B ∈ cheap N (activeRows N j)) :
    (∑ i, if B ⊆ (row i).image x then sign i else 0) = 0 := by
  by_cases hh : ∃ i, B ⊆ (row i).image x
  · obtain ⟨i,hi⟩ := hh
    let T := (univ : Finset (Fin 5)).filter (fun k => x k ∈ B)
    have hT : T.image x = B := by
      ext p
      refine mem_image.trans ⟨fun ⟨k,hk,e⟩ => e ▸ (mem_filter.mp hk).2, fun hp => ?_⟩
      obtain ⟨k,_,e⟩ := mem_image.mp (hi hp)
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
    have left (u : Fin 9) : B ⊆ (row u).image x ↔ T ⊆ row u := by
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
    have hn : T ≠ {3,4} := by
      intro e
      have hsmall := (mem_filter.mp hb).2
      rw [← hT,e] at hsmall
      apply hf.2.1.not_ge
      simpa [hf.1.eq_iff] using hsmall
    simp_rw [left]
    exact low T hp hl hn
  · push Not at hh
    simp [hh]

theorem scalar (j : ℕ) (hf : fits N x) (c : Pattern → ℚ) :
    ∑ i, (sign i : ℚ)*(1-∑ B ∈ cheap N (activeRows N j),
      c B * pulse B ((row i).image x)) = 1 := by
  simp only [mul_sub,mul_one,mul_sum,sum_sub_distrib]
  have hm : ∑ i, (sign i : ℚ) = 1 := by exact_mod_cast total
  rw [hm,sum_comm,sub_eq_self]
  refine sum_eq_zero fun B hb => ?_
  have h : (∑ i, (sign i : ℚ)*pulse B ((row i).image x)) = 0 := by
    have ht := congrArg (fun a : ℤ => (a:ℚ)) (cancel hf hb)
    simpa [pulse] using ht
  rw [← mul_zero (c B),← h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cauchy (f : Fin 9 → ℚ) (h : ∑ i, (sign i : ℚ) * f i = 1) :
    1/15 ≤ ∑ i, (f i)^2 := by
  have hp : ∑ i, (sign i : ℚ)^2 = 15 := by exact_mod_cast power
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => (sign i : ℚ)) f
  rw [h,hp] at hs
  linarith

end Xinghan.Nine
