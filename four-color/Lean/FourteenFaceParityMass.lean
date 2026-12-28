import FourteenFaceParityDetect

/-! 对任意不碰边界的点集，混合面的张数与这些顶点在面表里的总出现次数同奇偶。 -/

namespace Xinghan.Joint.FaceParity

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

noncomputable def countAt (fs : List (Face V)) (h : V → Bool) :=
  total (fs.flatMap sides) (fun x _ => one (h x))

def diff (h : V → Bool) (x y : V) : Int := if h x = h y then 0 else 1

def both (h : V → Bool) (x y : V) : Int := if h x && h y then 1 else 0

theorem avg (h : V → Bool) (x y : V) :
    diff h x y + 2 * both h x y = one (h x) + one (h y) := by
  have i := Bool.eq_false_or_eq_true (h x)
  have j := Bool.eq_false_or_eq_true (h y)
  unfold diff both one
  grind only

theorem count (h : V → Bool) (ts : List (Face V)) :
    total (ts.flatMap sides) (diff h) + 2 * total (ts.flatMap sides) (both h) =
      2 * countAt ts h := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have a := avg h x y
    have b := avg h y z
    have c := avg h z x
    unfold countAt at *
    simp only [List.flatMap_cons,total_append]
    have j (W : V → V → Int) := row_at W x y z
    unfold row at j
    simp only [j]
    omega

theorem even_sum (m : Surface G.edge Y fs) (a : ∀ x y, W x y = W y x)
    (n : ∀ i, W (Y i) (Y (Shadow.next i)) = 0) : total (fs.flatMap sides) W % 2 = 0 := by
  obtain ⟨_,D,t⟩ := m
  have u : total (border Y) W = 0 := by
    have a := n .p
    have b := n .q
    have c := n .r
    have d := n .s
    have e := n .t
    simp only [Shadow.next] at a b c d e
    simp [border,total,a,b,c,d,e]
  have k : (fun x y => W y x) = W := funext fun _ => funext fun _ => a _ _
  rw [Surgery.perm_total t,total_append,total_append,Area.reversed,u,k]
  omega

theorem mass (m : sheet G v Y fs) (z : ∀ i, h (Y i) = false) :
    total (fs.flatMap sides) (diff h) % 4 = (2 * countAt fs h) % 4 := by
  have t := count h fs
  have u := even_sum m.shortest.1 (W := both h)
    (fun x y => by simp [both,Bool.and_comm]) (fun i => by simp [both,z])
  omega

end Xinghan.Joint.FaceParity
