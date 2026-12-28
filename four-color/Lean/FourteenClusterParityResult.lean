import FourteenClusterParityBreak

/-! 一位能不能扩成两位，只需检查各张面的混合性与每一个不碰五圈的同值连通簇。 -/

namespace Xinghan.Joint.ClusterParity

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

noncomputable def oddCount (s : List V) (d : V → Int) (h : V → Bool) :=
  (s.filter fun x => h x && decide (d x % 2 = 1)).length

theorem residue (s : List V) (d : V → Int) (h : V → Bool) :
    weight s d h % 2 = (oddCount s d h : Int) % 2 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold weight oddCount at *
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    by_cases k : h i = true
    · by_cases t : d i % 2 = 1 <;> simp [k,t] <;> omega
    simp [k,ih]

def balancedInside (G : Graph V) (s : List V) (Y : Seat → V) (μ : V → Bool) :=
  ∀ x ∈ s, enclosed G Y μ x → oddCount s (degree G s) (piece G μ x) % 2 = 0

theorem equivalence (m : sheet G v Y fs) (a : Supports (cut G v) s) :
    even (cut G v) Y fs μ ↔ balancedInside (cut G v) s Y μ := by
  constructor
  · intro t x _ i
    have h := one_piece i
    have r := t _ h
    rw [census m a h.2,residue] at r
    omega
  intro t h i
  rw [census m a i.2]
  apply by_piece _ _ i
  intro x v k
  have l := t x v k
  rw [residue]
  omega

theorem extend_iff (m : sheet G v Y fs) (a : Supports (cut G v) s) :
    extendsFirst (cut G v) μ ↔ thin fs μ ∧ balancedInside (cut G v) s Y μ := by
  rw [criterion m,equivalence m a]

end Xinghan.Joint.ClusterParity
