import FourteenOddFlowLocal

/-! 两张三角面共用一条边，测试函数在两张面上必须读到相同的端点值。 -/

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

theorem all_faces (m : sheet G v Y fs) (a : Proper (cut G v).edge g) (h : V → Bool)
    (i : ts ⊆ fs) : total (ts.flatMap sides) (localEdge g h) = countAt ts h +
      total (ts.flatMap sides) (corner fs g h) := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have j := ih (fun _ k => i (List.mem_cons_of_mem _ k))
    have t := face_formula m a (show CyclicFace fs x y z from .inl (i List.mem_cons_self)) h
    unfold row at t
    unfold countAt at *
    simp only [List.flatMap_cons,total_append]
    omega

theorem even_total (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (r : ∀ i, h (Y i) = false) :
    countAt fs h % 2 = total (fs.flatMap sides) (corner fs g h) % 2 := by
  have t := all_faces m a h (List.Subset.refl fs)
  have b := even_sum m.shortest.1 (W := localEdge g h)
    (fun x y => by unfold localEdge; grind only) (by intro i; simp [localEdge,r,one])
  omega

noncomputable def current (fs : List (Face V)) (g : V → Color) (x y : V) :=
  leftBit fs g x y - leftBit fs g y x

noncomputable def payment (W : V → V → Int) (h : V → Bool) (x y : V) :=
  W x y * (one (h x) - one (h y))

theorem pair (fs : List (Face V)) (g : V → Color) (h : V → Bool) (x y : V) :
    (corner fs g h x y + corner fs g h y x) % 2 = payment (current fs g) h x y % 2 := by
  have t : corner fs g h x y + corner fs g h y x = payment (current fs g) h x y +
      2 * (one (h y) * leftBit fs g x y + one (h x) * leftBit fs g y x) := by
    unfold corner payment current
    grind only
  omega

theorem paired (fs : List (Face V)) (g : V → Color) (h : V → Bool) (D : List (Edge V)) :
    (total D (corner fs g h) + total D (fun x y => corner fs g h y x)) % 2 =
      total D (payment (current fs g) h) % 2 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have t := pair fs g h x y
    simp only [total_cons]
    omega

end Xinghan.Joint.OddFlow
