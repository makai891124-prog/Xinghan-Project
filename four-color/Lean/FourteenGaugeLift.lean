import ThirteenCompletionResult

/-! 整数读数只在模 k 下反对称。先在支撑上的每条无向边任择一个方向，为树上的积分取代表。 -/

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


def skew (G : Graph V) (k : Int) (W : V → V → Int) :=
  ∀ x y, G.edge x y → k ∣ W x y + W y x

def primitive (G : Graph V) (k : Int) (W : V → V → Int) :=
  ∃ p : V → Int, ∀ x y, G.edge x y → k ∣ W x y - (p y - p x)

def flat (fs : List (Face V)) (k : Int) (W : V → V → Int) :=
  ∀ x y z, CyclicFace fs x y z → k ∣ W x y + W y z + W z x

noncomputable def liftEdge (s : List V) (W : V → V → Int) (x y : V) : Int :=
  if s.idxOf x < s.idxOf y then W x y
  else if s.idxOf y < s.idxOf x then -W y x else 0

theorem lift_skew (s : List V) (W : V → V → Int) (x y : V) :
    liftEdge s W x y = -liftEdge s W y x := by
  unfold liftEdge
  split <;> split <;> omega

theorem index_distinct (p : Supports G s) (h : G.edge x y) : s.idxOf x ≠ s.idxOf y := by
  intro e
  obtain ⟨a,b⟩ := p.2 _ _ h
  have u := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a)
  have w := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b)
  simp only [e] at u
  have k : x = y := u.symm.trans w
  exact G.irr y (k ▸ h)

theorem lift_residue (p : Supports G s) (h : G.edge x y) (b : skew G k W) :
    k ∣ W x y - liftEdge s W x y := by
  have d := index_distinct p h
  unfold liftEdge
  split
  · simp
  split
  · rw [Int.sub_neg]
    exact b x y h
  omega

end Xinghan.Joint.Gauge
