import FlatWitness
namespace Xinghan.StarFour
open Finset Parity

/-- Central triangle bcx with the three wings abc, abx, acx.
The indices a,b,c,x are 0,1,2,3 respectively. -/
def row : Fin 11 → Finset (Fin 4) :=
  ![{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1},{0,2},{0,3},{0},{1},{2},{3}]

def sign : Fin 11 → ℤ := ![1,1,1,-1,-2,-2,-2,3,1,1,1]

theorem total : ∑ i, sign i = 2 := by decide +kernel
theorem expense : ∑ i, |sign i| = 16 := by decide +kernel
theorem power : ∑ i, (sign i)^2 = 28 := by decide +kernel

theorem size : ∀ i, (row i).card ≤ 3 := by decide +kernel

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 16384 in
/-- Doubled indices include singleton moments. -/
theorem cheap_pair : ∀ x y : Fin 4, 
    (∑ i : Fin 11, if x ∈ row i ∧ y ∈ row i then sign i else 0) = 0 := by
  decide +kernel

theorem low (T : Finset (Fin 4)) (ht : T.Nonempty)
    (h : T.card ≤ 2) :
    (∑ i : Fin 11, if T ⊆ row i then sign i else 0) = 0 := by
  have h₀ := card_pos.mpr ht
  have hh : ∃ x y, T = {x,y} := by
    rcases eq_or_lt_of_le h with he|hl
    · obtain ⟨x,y,_,e⟩ := card_eq_two.mp he
      exact ⟨x,y,e⟩
    obtain ⟨x,e⟩ := card_eq_one.mp (show T.card = 1 by omega)
    exact ⟨x,x,by rw [e]; simp⟩
  obtain ⟨x,y,rfl⟩ := hh
  simpa only [insert_subset_iff,singleton_subset_iff] using cheap_pair x y

def fits (N : ℕ) (x : Fin 4 → ℕ) : Prop :=
  Function.Injective x ∧ 
    ∀ i, (row i).card = 3 → N < (∏ q ∈ (row i).image x, q)^2

variable {N j : ℕ} {x : Fin 4 → ℕ}

theorem cancel (hf : fits N x) {B : Pattern} (hb : B ∈ cheap N (activeRows N j)) :
    (∑ i, if B ⊆ (row i).image x then sign i else 0) = 0 := by
  by_cases hh : ∃ i, B ⊆ (row i).image x
  · obtain ⟨i,hi⟩ := hh
    let T := (univ : Finset (Fin 4)).filter (fun k => x k ∈ B)
    have hT : T.image x = B := by
      ext p
      refine mem_image.trans ⟨fun ⟨k,hk,e⟩ => e ▸ (mem_filter.mp hk).2, fun hp => ?_⟩
      obtain ⟨k,_,e⟩ := mem_image.mp (hi hp)
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
    have left (u : Fin 11) : B ⊆ (row u).image x ↔ T ⊆ row u := by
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
      apply (hf.2 i (by omega)).not_ge
      rw [← he,hT]
      exact (mem_filter.mp hb).2
    simp_rw [left]
    exact low T hp hl
  · push Not at hh
    simp [hh]

theorem scalar (j : ℕ) (hf : fits N x) (c : Pattern → ℚ) :
    ∑ i, (sign i : ℚ)*(1-∑ B ∈ cheap N (activeRows N j),
      c B * pulse B ((row i).image x)) = 2 := by
  simp only [mul_sub,mul_one,mul_sum,sum_sub_distrib]
  have hm : ∑ i, (sign i : ℚ) = 2 := by exact_mod_cast total
  rw [hm,sum_comm,sub_eq_self]
  refine sum_eq_zero fun B hb => ?_
  have h : (∑ i, (sign i : ℚ)*pulse B ((row i).image x)) = 0 := by
    have ht := congrArg (fun a : ℤ => (a:ℚ)) (cancel hf hb)
    simpa [pulse] using ht
  rw [← mul_zero (c B),← h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cauchy (f : Fin 11 → ℚ) (h : ∑ i, (sign i : ℚ) * f i = 2) :
    1/7 ≤ ∑ i, (f i)^2 := by
  have hp : ∑ i, (sign i : ℚ)^2 = 28 := by exact_mod_cast power
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => (sign i : ℚ)) f
  rw [h,hp] at hs
  linarith

end Xinghan.StarFour

