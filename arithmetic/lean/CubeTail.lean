import TailParity

namespace Xinghan.Uniform
open ArithmeticFunction

/-- The position of the window forces a larger cube divisor than the
generic label cutoff. The auxiliary cutoff L here is independent of the
one used to bound missing-label incidence. -/
theorem cube_floor {N j L p x y : ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (hp : p ∈ windows N j)
    (hxy : N-p = x^3*y) (hy : y^3 ≤ N) (hL : j^3*L^9 < N^2) : L < x := by
  have hmin : N ≤ j*(N-p) := by
    have hu := (Finset.mem_filter.mp hp).2.2.2
    have hd := Nat.mul_le_mul_right N (show 1 ≤ j by omega)
    rw [one_mul] at hd
    rw [Nat.sub_mul,one_mul] at hu
    rw [Nat.mul_sub]
    omega
  rw [hxy] at hmin
  by_contra! h
  apply (Nat.pow_le_pow_left hmin 3).not_gt
  calc
    _ = j^3*x^9*y^3 := by ring
    _ ≤ j^3*L^9*N := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) hy
    _ < N^2*N := Nat.mul_lt_mul_of_pos_right hL (by omega)
    _ = N^3 := by ring

theorem cube_exceptions {N j L : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T)
    (h0 : 0 < L) (hL : j^3*L^9 < N^2) :
    ((plus N T).card:ℚ) ≤ (N:ℚ)/(2*(L:ℚ)^2) := by
  let B := Finset.Icc (L+1) N
  let V (q : ℕ) := T.filter (fun p => q^3 ∣ N-p)
  have hs : plus N T ⊆ B.biUnion V := by
    intro p hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,x,y,hx,hy,_,hxy⟩ := (liouville_test hj hn ht hm).mp he
    have hxN := Nat.le_of_dvd (Nat.pos_of_ne_zero (activeNZ N j p (ht.1 hm)))
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hx).1)
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_Icc.mpr
      ⟨cube_floor hj hn (Finset.mem_filter.mp (ht.1 hm)).1 hxy (Finset.mem_filter.mp hy).2 hL,hxN.trans (Nat.sub_le _ _)⟩,Finset.mem_filter.mpr ⟨hm,y,hxy⟩⟩
  calc
    _ ≤ (↑(∑ q ∈ B, (V q).card):ℚ) := by
      exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ q ∈ B, (N:ℚ)/(q:ℚ)^3 := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have h₁ : 0 < q := (Nat.succ_pos L).trans_le (Finset.mem_Icc.mp hq).1
      rw [← Nat.cast_pow]
      exact div_load ht (q^3) (by positivity)
    _ ≤ _ := by
      apply cube_sum_le N L h0
      by_contra! h
      apply hL.not_ge
      calc
        _ ≤ L^2 := Nat.pow_le_pow_left h.le 2
        _ ≤ L^9 := Nat.pow_le_pow_right h0 (by decide)
        _ ≤ j^3*L^9 := by
          have hj' : 1 ≤ j^3 := by simpa using Nat.pow_le_pow_left (show 1 ≤ j by omega) 3
          simpa using Nat.mul_le_mul_right (L^9) hj'

theorem cube_odd_floor {N j L : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T)
    (h0 : 0 < L) (hL : j^3*L^9 < N^2) :
    (T.card:ℚ) - (N:ℚ)/(2*(L:ℚ)^2) ≤ ((minus N T).card:ℚ) := by
  have hs : T ⊆ plus N T ∪ minus N T := by
    intro p hp
    have he := liouville_apply (activeNZ N j p (ht.1 hp))
    rcases factor_parity hj hn ht hp with h | ⟨h,_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by rw [he,h]; norm_num⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,by rw [he,h]; norm_num⟩)
  have hv : (T.card:ℚ) ≤ ((plus N T).card:ℚ) + ((minus N T).card:ℚ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  linarith only [cube_exceptions hj hn ht h0 hL,hv]

end Xinghan.Uniform
