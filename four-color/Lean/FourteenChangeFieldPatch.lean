import FourteenChangeFieldCriterion

/-! 在任意一批顶点翻第一位。一张面若被分开，旧的那条同值边也必须被分开。 -/

namespace Xinghan.Joint.ChangeField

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
open Xinghan.Joint.OneSeat (binaryGoal single)
variable {ν η : V → Bool}
open Xinghan.Joint.OddFlow

def patch (μ η : V → Bool) (x : V) := decide (μ x ≠ η x)

def legal (fs : List (Face V)) (μ η : V → Bool) :=
  ∀ x y z, CyclicFace fs x y z → μ x = μ y → η x = η y → η y = η z

theorem patch_twice (μ η : V → Bool) : patch μ (patch μ η) = η := by
  funext x
  simp only [patch]
  have i := Bool.eq_false_or_eq_true (μ x)
  have j := Bool.eq_false_or_eq_true (η x)
  grind only

theorem toggle :
    patch μ η x = patch μ η y ↔ (μ x = μ y ↔ η x = η y) := by
  have i := Bool.eq_false_or_eq_true (μ x)
  have j := Bool.eq_false_or_eq_true (μ y)
  have k := Bool.eq_false_or_eq_true (η x)
  have l := Bool.eq_false_or_eq_true (η y)
  unfold patch
  grind only

theorem patch_rule (t : thin fs μ) : thin fs (patch μ η) ↔ legal fs μ η := by
  constructor
  · intro a x y z f e i
    have u := t _ _ _ f
    have j := a _ _ _ f
    have k := @toggle V x y μ η
    have l := @toggle V y z μ η
    unfold mixed at *
    grind only
  intro a x y z f
  have i := a _ _ _ f
  have j := a _ _ _ (rotate f)
  have k := a _ _ _ (rotate (rotate f))
  have w := t _ _ _ f
  have p := @toggle V x y μ η
  have q := @toggle V y z μ η
  have r := @toggle V z x μ η
  have u := @bit_unique (μ x) (μ y) (μ z)
  unfold mixed at *
  grind only

theorem lost (l : stays D μ W) (i : (x,y) ∈ D) :
    loss W (patch μ η) x y = loss W η x y := by
  have k := l _ _ i
  unfold loss
  have e := @toggle V x y μ η
  grind only

theorem payments (l : stays D μ W) (h η : V → Bool) :
    total D (payment (loss W (patch μ η)) h) = total D (payment (loss W η) h) := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ i
  simp only [payment,lost l i]

end Xinghan.Joint.ChangeField
