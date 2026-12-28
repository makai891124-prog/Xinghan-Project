import FourteenHiddenAxisMeet

/-! 将两张穿越证书分开积分，同一顶点保留两个读数。对每一张证书，只有对应路径可达的边可以承接变化。 -/

namespace Xinghan.Joint.Area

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis

def binary (p : V → Int) := ∀ x, p x = 0 ∨ p x = 1

def level (p : V → Int) (k : Int) := fun x => if p x = k then (0:Int) else 1

theorem level_bin (p : V → Int) (k : Int) : binary (level p k) := by
  intro x
  unfold level
  split <;> simp

def run_on (G : Graph V) (F : V → V → Prop) (p : V → Int) :=
  ∀ x y, G.edge x y → p x ≠ p y → F x y

theorem step_level (t : CutPath.step G F Y i j p) (k : Int) : run_on G F (level p k) := by
  intro x y e n
  apply Classical.byContradiction
  intro h
  apply n
  unfold level
  rw [t.off _ _ e h]

structure chart (G : Graph V) (Y : Seat → V) (o : Seat) (p q : V → Int)
    (F H : V → V → Prop) : Prop where
  xbit : binary p
  ybit : binary q
  base : values (fun i => p (Y i)) o 0 0 0 1 1
  tall : values (fun i => q (Y i)) o 0 1 1 1 0
  xstep : run_on G F p
  ystep : run_on G H q

theorem chart_of (w : Fixed.Wheel G v Y) {H : V → V → Prop}
    (a : CutPath.step (cut G v) F Y (next (next o)) (back o) p)
    (b : CutPath.step (cut G v) H Y o (next (next (next o))) q) :
    chart (cut G v) Y o (level p (p (Y o))) (level q (q (Y o))) F H := by
  have d := (w.view o).rim.1
  simp only [List.nodup_cons,List.not_mem_nil,List.mem_cons,pos,atSeat] at d
  refine ⟨level_bin _ _,level_bin _ _,?_,?_,step_level a _,step_level b _⟩
  · have t := a.ends o
    have u := a.ends (next o)
    have h := a.ends (next (next o))
    have k := a.ends (next (next (next o)))
    simp only [back,atSeat] at t u h k
    simp only [values,level]
    grind only
  have t := b.ends o
  have u := b.ends (next o)
  have h := b.ends (next (next o))
  have k := b.ends (next (next (next o)))
  simp only [values,level]
  grind only

end Xinghan.Joint.Area
