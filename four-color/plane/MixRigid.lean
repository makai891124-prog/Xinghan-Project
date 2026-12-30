import MixTilt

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

lemma on_three (g : Admissible h u) (o : Odd U.ncard) (t : borderSize G U = 3) :
    cut (net h) u U = 1 := g.2 _ o (by rw [third_cut,t];norm_num)

lemma blocked_size (hp : G.PlanarBridgeless) (g : Admissible h u)
    (o : Odd U.ncard) (e : idle h u U = 0) : 5 ≤ borderSize G U := by
  apply at_least_five h hp o
  intro b
  rw [idle,on_three g o b,b] at e
  norm_num at e

lemma rigid_three (g : Admissible h u) (z : 3 ≤ d)
    (o : Odd U.ncard) (t : borderSize G U = 3) :
    cut (net h) (tilt d u) U = 1 := by
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  have b := tilt_cut z h u U
  rw [idle,on_three g o t,t] at b
  norm_num at b
  apply mul_left_cancel₀ (by linarith : (d:ℚ) ≠ 0)
  linarith only [b]

lemma rigid_full (h : G.PlainCubic) (z : 3 ≤ d)
    (t : borderSize G U = d) (e : idle h u U = 0) :
    cut (net h) (tilt d u) U = 1 := by
  have a : 3 ≤ (d:ℚ) := by exact_mod_cast z
  have b := tilt_cut z h u U
  rw [e,t] at b
  apply mul_left_cancel₀ (by linarith : (d:ℚ) ≠ 0)
  linarith only [b]

theorem rigid_iff (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (o : Odd S.ncard) :
    cut (net h) (tilt (borderSize G U) u) S = 1 ↔
      borderSize G S = 3 ∨ Bottleneck h u S := by
  have t := three_edges h hp p.odd
  constructor
  · intro e
    have a : (3:ℚ) ≤ borderSize G U := by exact_mod_cast t
    have b := tilt_cut t h u S
    rw [e,mul_one] at b
    by_cases r : idle h u S = 0
    · right
      rw [r] at b
      have k : (borderSize G U : ℚ) = borderSize G S := by linarith only [b]
      have y : borderSize G U = borderSize G S := by exact_mod_cast k
      exact ⟨o,r,fun _ i j => y ▸ p.least _ i j⟩
    left
    have f : 2 ≤ idle h u S := by unfold idle;linarith only [room_two g.1 r]
    have c := mul_le_mul_of_nonneg_left (show (1:ℚ) ≤ idle h u S/2 by linarith)
      (sub_nonneg.mpr a)
    have k : (borderSize G S : ℚ) ≤ 3 := by linarith only [b,c]
    exact le_antisymm (by exact_mod_cast k) (three_edges h hp o)
  rintro (r|q)
  · exact rigid_three g t o r
  exact rigid_full h t (le_antisymm (q.least _ p.odd p.shut)
    (p.least _ q.odd q.shut)) q.shut

end Marginal

end Xinghan.Plane
