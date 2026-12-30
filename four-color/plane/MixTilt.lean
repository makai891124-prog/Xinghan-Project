import MixMinimum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

variable {S T : Set (Site G)}

variable {d m : ℕ}

def tilt (d : ℕ) (u : D → ℚ) := remnant (price d) u

omit [Fintype D] in
lemma tilt_one (z : 3 ≤ d) (e : u x = 1) :
    tilt d u x = 1/(d:ℚ) := by
  have q := price_lt z
  have p : 0 < 1 - price d := by linarith
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  rw [tilt,remnant,e,div_eq_div_iff p.ne' (by linarith : (d:ℚ) ≠ 0),price]
  have ne : (d:ℚ)-1 ≠ 0 := by linarith
  field_simp [ne]
  ring

omit [Fintype D] in
lemma tilt_zero (z : 3 ≤ d) (e : u x = 0) :
    tilt d u x = ((d:ℚ)-1)/(2*d) := by
  have q := price_lt z
  have p : 0 < 1 - price d := by linarith
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  rw [tilt,remnant,e,div_eq_div_iff p.ne' (by linarith : (2:ℚ)*d ≠ 0),price]
  have ne : (d:ℚ)-1 ≠ 0 := by linarith
  field_simp [ne]
  ring

lemma tilt_pos (z : 3 ≤ d) (g : Integral (net h) u) (x : D) :
    0 < tilt d u x := by
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  rcases g.binary x with b|b
  · rw [tilt_zero z b]
    exact div_pos (by linarith) (by linarith)
  rw [tilt_one z b]
  exact div_pos one_pos (by linarith)

theorem tilt_cut (z : 3 ≤ d) (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) :
    (d:ℚ) * cut (net h) (tilt d u) U =
      (borderSize G U : ℚ) + ((d:ℚ)-3) * (idle h u U/2) := by
  have q := price_lt z
  have p : 0 < 1 - price d := by linarith
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  rw [tilt,remnant_cut,idle,←mul_div_assoc,div_eq_iff p.ne',price]
  have ne : (d:ℚ)-1 ≠ 0 := by linarith
  field_simp [ne]
  ring

end Marginal

end Xinghan.Plane
