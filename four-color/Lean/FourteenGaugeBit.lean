import FourteenGaugeDirection

/-! 先把三个方向投影到任意一个二值通道。任何三角面上恰有两个通道差为一。 -/

namespace Xinghan.Joint.Gauge

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


def bit (r n : Int) : Int := if n % 3 = r then 0 else 1

theorem channels {a b c r : Int} (u : a%3 ≠ b%3) (v : b%3 ≠ c%3) (w : c%3 ≠ a%3)
    (l : 0 ≤ r) (h : r < 3) : bit r a + bit r b + bit r c = 2 := by
  unfold bit
  split <;> split <;> split <;> omega

theorem edge_separate (d : aligned G W) (f : validFaces G fs) (h : local_frames fs W)
    (t : CyclicFace fs x y z) : W x y % 3 ≠ W y z % 3 := by
  have a := h.nonzero _ _ _ (rotate t)
  unfold turn at a
  rw [← d x y (tri_edges f t).1] at a
  omega

theorem project_bit (p : exact_table G fs) (f : validFaces G fs)
    (d : aligned G W) (h : local_frames fs W) (r : Int) (l : 0 ≤ r) (u : r < 3) :
    ∃ a : V → Int, ∀ x y, G.edge x y → 2 ∣ bit r (W x y) - (a y - a x) := by
  apply p 2 (fun x y => bit r (W x y))
  · intro x y e
    dsimp only
    rw [d _ _ e,Int.dvd_iff_emod_eq_zero]
    omega
  intro x y z t
  dsimp only
  rw [channels (edge_separate d f h t) (edge_separate d f h (rotate t))
    (edge_separate d f h (rotate (rotate t))) l u]
  exact Int.dvd_refl _

def parity (a : Int) : Bool := decide (a % 2 = 1)

theorem parity_iff {r n a b : Int} (h : 2 ∣ bit r n - (b-a)) :
    parity a = parity b ↔ n % 3 = r := by
  rw [Int.dvd_iff_emod_eq_zero] at h
  simp only [parity,decide_eq_decide]
  unfold bit at h
  split at h <;> omega

end Xinghan.Joint.Gauge
