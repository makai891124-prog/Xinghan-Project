import Frontier

namespace Xinghan.Parity
open Finset

/-- An observer sees the same total positive and negative multiplicities
on every affordable test. There is no balancing requirement on the unit. -/
def tally (N j : ℕ) : Prop :=
  ∃ a : ℕ → ℤ,
    (∀ B ∈ cheap N (activeRows N j),
      (∑ p ∈ (activeRows N j).filter (fun p => B ⊆ lab N p), a p) = 0) ∧
    0 < ∑ p ∈ activeRows N j, (a p)^2 ∧
    2 * (∑ p ∈ activeRows N j, (a p)^2) ≤ (∑ p ∈ activeRows N j, a p)^2

theorem clear_rows (R : Finset ℕ) (z : ℕ → ℚ) :
    ∃ (s : ℚ) (a : ℕ → ℤ), 0 < s ∧ ∀ p ∈ R, (a p : ℚ) = s * z p := by
  let d := fun p => (z p).den
  refine ⟨((∏ p ∈ R, d p : ℕ) : ℚ),
    fun p => (↑(∏ k ∈ R.erase p, d k) : ℤ) * (z p).num, ?_, fun p hp => ?_⟩
  · exact_mod_cast prod_pos (fun p _ => (z p).den_pos)
  · have hd : (↑(d p) : ℚ) ≠ 0 := by exact_mod_cast (z p).den_ne_zero
    have h : ((z p).num : ℚ) = z p * (d p : ℚ) :=
      (div_eq_iff hd).mp (z p).num_div_den
    rw [← prod_erase_mul _ d hp, Int.cast_mul,Int.cast_natCast,Nat.cast_mul,h]
    ring

theorem scaled (N j : ℕ) (a : ℕ → ℤ) (z : ℕ → ℚ) (s : ℚ)
    (h : ∀ p ∈ activeRows N j, (a p : ℚ) = s * z p) :
    (∀ B : Pattern, ((∑ p ∈ (activeRows N j).filter (fun p => B ⊆ lab N p), a p : ℤ) : ℚ) =
      s * (∑ p ∈ activeRows N j, z p * pulse B (small N (N-p)))) ∧
    ((∑ p ∈ activeRows N j, (a p)^2 : ℤ) : ℚ) = s^2 * power N j z ∧
    ((∑ p ∈ activeRows N j, a p : ℤ) : ℚ) = s * mass N j z := by
  refine ⟨fun B => ?_,?_,?_⟩
  · rw [Int.cast_sum,sum_filter,mul_sum]
    exact sum_congr rfl fun p hp => by simp [h p hp,pulse,lab]
  · rw [Int.cast_sum,power,mul_sum]
    exact sum_congr rfl fun p hp => by rw [Int.cast_pow,h p hp,mul_pow]
  · rw [Int.cast_sum,mass,mul_sum]
    exact sum_congr rfl h

theorem integer_iff (N j : ℕ) (hn : 0 < N) :
    tally N j ↔ obstruction N j := by
  rw [obstruction_iff N j hn]
  unfold ratioSafe
  push Not
  constructor
  · rintro ⟨a,ha,hp,he⟩
    let z := fun p => (a p : ℚ)
    obtain ⟨e,f,g⟩ := scaled N j a z 1 (fun p _ => (one_mul _).symm)
    simp only [one_pow,one_mul] at e f g
    refine ⟨z,fun B hb => ?_,?_,?_⟩
    · rw [← e B,ha B hb,Int.cast_zero]
    · rw [← f]
      exact_mod_cast hp
    · rw [← f,← g]
      exact_mod_cast he
  · rintro ⟨z,hz,hp,he⟩
    obtain ⟨s,a,hs,h⟩ := clear_rows (activeRows N j) z
    obtain ⟨e,f,g⟩ := scaled N j a z s h
    refine ⟨a,fun B hb => ?_,?_,?_⟩
    · have q := e B
      rw [hz B hb,mul_zero] at q
      exact_mod_cast q
    · have q := (f.symm ▸ (mul_pos (sq_pos_of_pos hs) hp) :
        (0:ℚ) < ((∑ p ∈ activeRows N j, (a p)^2 : ℤ) : ℚ))
      exact_mod_cast q
    · have q : 2 * ((∑ p ∈ activeRows N j, (a p)^2 : ℤ) : ℚ) ≤
          ((∑ p ∈ activeRows N j, a p : ℤ) : ℚ)^2 := by
        rw [f,g,mul_pow,mul_left_comm]
        exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
      exact_mod_cast q

end Xinghan.Parity
