import FourteenOneSeatLabel

/-! 一般四色的新等价。只求一个二值标价，每张面非同值，每个内簇有偶数个奇度点，五圈仅一处取真。 -/

namespace Xinghan.Joint.OneSeat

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Shadow (atSeat)
open Xinghan.Boundary (exchange exchange_twice)

def binaryGoal (G : Graph V) (s : List V) (Y : Seat → V) (fs : List (Face V)) :=
  ∃ μ : V → Bool, single Y μ ∧ thin fs μ ∧ balancedInside G s Y μ

theorem equivalence (m : sheet G v Y fs) (a : Supports (cut G v) s) :
    Colorable G.edge ↔ binaryGoal (cut G v) s Y fs := by
  constructor
  · intro h
    obtain ⟨μ,t,b⟩ := split m.wheel h
    exact ⟨μ,t,(extend_iff m a).mp b⟩
  rintro ⟨μ,t,b⟩
  exact fill m.wheel t ((extend_iff m a).mpr b)

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → binaryGoal (cut G v) (s.erase v) Y fs

theorem four_iff_binary : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m
    apply (equivalence (StripFlow.underlying m) (cut_support m.supp)).mp
    exact (double_iff m.wheel.rim rfl).mp (h V G s v Y fs m)
  intro h V G s v Y fs m
  apply (double_iff m.wheel.rim rfl).mpr
  exact (equivalence (StripFlow.underlying m) (cut_support m.supp)).mpr (h V G s v Y fs m)

end Xinghan.Joint.OneSeat
