import ThirteenCoreOne

/-! 循环换角保持三角面的整数净次数。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

noncomputable def charge (fs : List (Face V)) (a x y : V) := flow (linkTable fs a) x y

theorem charge.neg (fs : List (Face V)) (a x y : V) :
    charge fs a y x = -charge fs a x y := flow_skew (linkTable fs a) y x

noncomputable def slot (a x y i j k : V) : Int := if i = a then unitEdge x y j k else 0

theorem slot_terms (a x y i j k : V) :
    slot a x y i j k = unitOf (i = a ∧ j = x ∧ k = y) - unitOf (i = a ∧ k = x ∧ j = y) := by
  by_cases e : i = a
  · simp only [slot,unitEdge,e,ite_true,true_and]
  simp [slot,e,unitOf]

theorem charge_cons (fs : List (Face V)) (i j k a x y : V) :
    charge ((i,j,k) :: fs) a x y =
      slot a x y i j k + slot a x y j k i + slot a x y k i j + charge fs a x y := by
  simp only [charge,flow,table_cons,Stream.around,total_append,trace_sum,slot]

theorem charge.rotate (fs : List (Face V)) (a x y : V) :
    charge fs a x y = charge fs x y a := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨i,j,k⟩ := t
    simp only [charge_cons,ih,slot_terms,and_comm,and_assoc,and_left_comm]
    omega

theorem charge.turn (fs : List (Face V)) (a x y : V) :
    charge fs a x y = charge fs y a x := (charge.rotate fs y a x).symm

theorem charge.has (m : charge fs a x y ≠ 0) :
    CyclicFace fs a x y ∨ CyclicFace fs a y x := by
  rcases net_mem m with e|e
  · exact .inl (mem_table.mp e)
  exact .inr (mem_table.mp e)
end Xinghan.Joint.Core
