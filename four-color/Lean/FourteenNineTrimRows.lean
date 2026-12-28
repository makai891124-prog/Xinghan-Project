import FourteenConnectedSignsResult

/-! 九点图。两次整批改动分别保持第一位，收敛到同一份面和。 -/

namespace Xinghan.Joint.NineTrim

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream


open Xinghan.Joint.ExchangeDisk
open Xinghan.Joint.ExchangeDisk.Point
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.CommonEdge (fromPanel)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.SquareStep (feeds narrow label small centered)
open Xinghan.Joint.FrozenRoutes (code)
variable {g : Point → Color} {F : Point → Point → Int}

open Xinghan.Joint.NineSigns (same cells)

def revised (t : Bool) : Point → Color
  | P | R | O => ca
  | S => cc
  | Q | I => cb
  | T | U => cd
  | V => if t then cc else cb
  | W => if t then ca else cc

def out : Point → Color
  | P | S | W => ca
  | Q | V | I => cc
  | R | T | U => cb
  | O => cd

theorem good (t : Bool) : Proper disk.edge (revised t) := by
  intro i j e
  obtain ⟨k,n,l⟩ := e
  rcases k with f|f <;> cases f <;> simp_all [revised,ca,cb,cc,cd,tones] <;> split <;> simp

theorem stays (t : Bool) :
    (∀ j, revised t (rim j) = initial t (rim j)) ∧
    ∀ x, (revised t x).2 = (initial t x).2 := by
  constructor
  · intro j; cases j <;> rfl
  intro x
  cases x <;> cases t <;> rfl

theorem full : Proper graph.edge out := by
  intro x y h
  rcases h with t|t <;> cases t <;> simp [out,ca,cb,cc,cd,tones]

theorem same_after (t : Bool) : same (revised t) out := by
  intro f h
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases t <;> rfl

theorem adjacent : feeds rim .q (fromPanel out) := by
  intro i
  cases i <;> rfl

theorem strict :
    (∀ t, Proper disk.edge (revised t) ∧ (∀ i, revised t (rim i) = initial t (rim i)) ∧
      (∀ x, (revised t x).2 = (initial t x).2) ∧ same (revised t) out) ∧
    Proper graph.edge out ∧ feeds rim .q (fromPanel out) ∧
    ¬∃ g, Proper graph.edge g ∧ same (initial true) g :=
  ⟨fun t => ⟨good t,(stays t).1,(stays t).2,same_after t⟩,full,adjacent,NineSigns.contrast.2.2⟩

end Xinghan.Joint.NineTrim
