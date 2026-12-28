import FourteenOneSeatResult

/-! 给定一份着色，只在第一位相同的有向边上记录左侧第三点的第二位。 -/

namespace Xinghan.Joint.OddFlow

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

noncomputable def leftBit (fs : List (Face V)) (g : V → Color) (x y : V) : Int :=
  if first g x = first g y ∧ ∃ z, CyclicFace fs x y z ∧ second g z = true then 1 else 0

noncomputable def corner (fs : List (Face V)) (g : V → Color) (h : V → Bool) (x y : V) :=
  (one (h x) + one (h y)) * leftBit fs g x y

noncomputable def localEdge (g : V → Color) (h : V → Bool) (x y : V) :=
  if first g x = first g y then one (h x) + one (h y)
  else one (h x) * one (second g y) + one (h y) * one (second g x)

theorem at_face (m : sheet G v Y fs) (t : CyclicFace fs x y z) :
    leftBit fs g x y = if first g x = first g y then one (second g z) else 0 := by
  have e : (∃ w, CyclicFace fs x y w ∧ second g w = true) ↔ second g z = true := by
    refine ⟨fun ⟨w,f,k⟩ => ?_,fun k => ⟨_,t,k⟩⟩
    have r := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate t))
    exact r ▸ k
  unfold leftBit
  rw [e]
  unfold one
  grind only

theorem twice (a : Proper G.edge g) (e : G.edge x y) (k : first g x = first g y) :
    one (second g x) + one (second g y) = 1 := by
  rw [Repaint.steady a e k]
  cases second g x <;> rfl

theorem face_formula (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (t : CyclicFace fs x y z) (h : V → Bool) :
    row (localEdge g h) (x,y,z) = row (fun i _ => one (h i)) (x,y,z) +
      row (corner fs g h) (x,y,z) := by
  obtain ⟨p,q,r⟩ := tri_edges m.shortest.1.1 t
  have i := twice a p
  have j := twice a q
  have k := twice a r
  have b := not_flat a m.shortest.1.1 x y z t
  have u := @bit_unique (first g x) (first g y) (first g z)
  unfold mixed at b
  rw [row_at,row_at,row_at]
  unfold corner localEdge
  rw [at_face m t,at_face m (rotate t),at_face m (rotate (rotate t))]
  grind only

end Xinghan.Joint.OddFlow
