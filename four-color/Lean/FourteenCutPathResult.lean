import FourteenCutPathFollow

/-! 把可用范围收紧到从起点确实可达的边，再应用整数势。在共同边上可以同时给出两条可达记录。 -/

namespace Xinghan.Joint.CutPath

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
variable {F : V → V → Prop} {g₁ : Edge V}

def reachable (fs : List (Face V)) (F : V → V → Prop) (e : Edge V) (x y : V) :=
  passes fs F e (x,y)

theorem restrict_path (h : passes fs F e f) : passes fs (reachable fs F e) e f := by
  induction h with
  | start t => exact .start (.start t)
  | step p a t ih => exact .step ih a (.step p a t)

theorem both_ways (d : undirected G F) (fs : List (Face V)) (e : Edge V) :
    undirected G (reachable fs F e) := by
  intro x y t q
  exact .step q (.inl (.reverse _ _)) (d x y t q.ends)

theorem interlace (m : Completion.scene G s v Y fs) {H : V → V → Prop} (d : undirected (cut G v) F)
    (o : Seat) (r : passes fs F (edge Y (next (next o))) (edge Y (back o)))
    (t : passes fs H (edge Y o) (edge Y (next (next (next o))))) :
    ∃ x y, (cut G v).edge x y ∧
      passes fs F (edge Y (next (next o))) (x,y) ∧ passes fs H (edge Y o) (x,y) := by
  apply overlap m (both_ways d fs _) (restrict_path r) (restrict_path t)
  intro p q
  have a := q.ends o
  have b := q.ends (next o)
  have c := q.ends (next (next o))
  have d := (m.wheel.view o).rim.1
  simp only [List.nodup_cons,List.not_mem_nil,List.mem_cons,pos,atSeat] at d
  simp only [back,atSeat] at a b c
  grind only

theorem channel (d : aligned G U) (α β : Int) :
    undirected G (fun x y => Axis.selected α β (U x y)) := by
  intro i j e h
  rw [← d _ _ e]
  exact h

end Xinghan.Joint.CutPath
