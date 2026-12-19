import Mathlib

namespace Xinghan.Selberg
open Finset

noncomputable def row (a : ℕ → ℝ) (r i : ℕ) : ℝ :=
  if r ∣ i then a i / (i:ℝ) else 0

theorem entry (S : Finset ℕ) (a : ℕ → ℝ)
    (hp : ∀ i ∈ S, 0 < i)
    (hd : ∀ i ∈ S, ∀ r : ℕ, r ∣ i → r ∈ S)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) :
    a i * a j / Nat.lcm i j =
    ∑ r ∈ S, (Nat.totient r : ℝ) * (row a r i * row a r j) := by
  have hg := (Nat.gcd_pos_of_pos_left j (hp i hi)).ne'
  have hs : S.filter (fun r => r ∣ Nat.gcd i j) = (Nat.gcd i j).divisors := by
    ext r
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hg⟩, fun h => ⟨hd i hi r (h.1.trans (Nat.gcd_dvd_left _ _)),h.1⟩⟩
  have hv : (∑ r ∈ S with r ∣ Nat.gcd i j, (Nat.totient r : ℝ)) = Nat.gcd i j := by
    rw [hs]
    exact_mod_cast Nat.sum_totient (Nat.gcd i j)
  have h₁ : (0:ℝ) < Nat.lcm i j := by exact_mod_cast Nat.lcm_pos (hp i hi) (hp j hj)
  have h₂ : (0:ℝ) < i := by exact_mod_cast hp i hi
  have h₃ : (0:ℝ) < j := by exact_mod_cast hp j hj
  have h₄ : (Nat.gcd i j:ℝ) * Nat.lcm i j = (i:ℝ)*j := by
    exact_mod_cast Nat.gcd_mul_lcm i j
  calc
    _ = (Nat.gcd i j : ℝ) * ((a i / i) * (a j / j)) := by
      field_simp
      linear_combination -a i * a j * h₄
    _ = _ := by
      rw [← hv, sum_mul, sum_filter]
      refine sum_congr rfl ?_
      intro r hr
      by_cases hx : r ∣ i <;> by_cases hy : r ∣ j <;>
        simp [row, Nat.dvd_gcd_iff, hx, hy]

theorem diagonalize (S : Finset ℕ) (a : ℕ → ℝ)
    (hp : ∀ i ∈ S, 0 < i)
    (hd : ∀ i ∈ S, ∀ r : ℕ, r ∣ i → r ∈ S) :
    (∑ i ∈ S, ∑ j ∈ S, a i * a j / Nat.lcm i j) =
    ∑ r ∈ S, (Nat.totient r : ℝ) * (∑ i ∈ S, row a r i)^2 := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ S,
           (Nat.totient r : ℝ) * (row a r i * row a r j) := by
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => entry S a hp hd hi hj
    _ = ∑ i ∈ S, ∑ r ∈ S, ∑ j ∈ S,
           (Nat.totient r : ℝ) * (row a r i * row a r j) := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro r hr
      rw [sq, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [mul_sum]

theorem normalized (S : Finset ℕ) (a : ℕ → ℝ)
    (hp : ∀ i ∈ S, 0 < i)
    (hd : ∀ i ∈ S, ∀ r : ℕ, r ∣ i → r ∈ S)
    (J : ℝ) (hJ : 0 < J) (hJ' : (∑ r ∈ S, 1 / (Nat.totient r : ℝ)) = J)
    (scale : ∀ r ∈ S,
      (∑ i ∈ S, row a r i)^2 = 1 / ((Nat.totient r : ℝ) * J)^2) :
    (∑ i ∈ S, ∑ j ∈ S, a i * a j / Nat.lcm i j) = 1 / J := by
  rw [diagonalize S a hp hd]
  calc
    _ = ∑ r ∈ S, (1 / (Nat.totient r : ℝ)) / J^2 := by
      refine sum_congr rfl ?_
      intro r hr
      have hn : (0:ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr (hp r hr)
      rw [scale r hr]
      field_simp
    _ = 1 / J := by
      rw [← sum_div, hJ']
      field_simp

end Xinghan.Selberg
