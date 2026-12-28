import FourteenCubicPolar

/-! 把零从读数扩大到缺面的位置。保留原来的面表、朝向与内点平衡，显式记录哪些位置还得填。 -/

namespace Xinghan.Joint.Pieces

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

def rest (A : V → V → V → Prop) := fun x y z => ¬A x y z

def join (σ τ : V → V → V → Int) := fun x y z => σ x y z + τ x y z

structure piece (Y : Seat → V) (fs : List (Face V)) (A : V → V → V → Prop)
    (σ : V → V → V → Int) : Prop where
  on_set : ∀ x y z, CyclicFace fs x y z → A x y z → signed (σ x y z)
  off_set : ∀ x y z, CyclicFace fs x y z → ¬A x y z → σ x y z = 0
  agree : ∀ x y z, CyclicFace fs x y z → σ x y z = σ y z x
  close : ∀ x, internal Y x → charge fs σ x = 0

theorem joined (fs : List (Face V)) (σ τ : V → V → V → Int) (x : V) :
    charge fs (join σ τ) x = (charge fs σ x + charge fs τ x) % 3 := by
  change total (linkTable fs x) (fun i j => σ x i j + τ x i j) % 3 = _
  rw [total_add]
  unfold charge
  omega

theorem piece.opposite (a : piece Y fs A σ) : piece Y fs A (inverse σ) := by
  constructor
  · intro i j k t e
    have := a.on_set _ _ _ t e
    unfold inverse signed at *
    omega
  · intro i j k t e
    unfold inverse
    rw [a.off_set _ _ _ t e]
    rfl
  · intro i j k t
    unfold inverse
    rw [a.agree _ _ _ t]
  intro x n
  rw [neg_charge,a.close x n]
  rfl

theorem fill (a : piece Y fs A σ) (b : piece Y fs (rest A) τ) :
    balanced Y fs (join σ τ) := by
  constructor
  · intro i j k t
    unfold join
    by_cases h : A i j k
    · rw [b.off_set _ _ _ t (fun n => n h),Int.add_zero]
      exact a.on_set _ _ _ t h
    rw [a.off_set _ _ _ t h,Int.zero_add]
    exact b.on_set _ _ _ t h
  · intro i j k t
    unfold join
    rw [a.agree _ _ _ t,b.agree _ _ _ t]
  intro x n
  rw [joined,a.close _ n,b.close _ n]
  rfl

theorem piece.rest_rest (a : piece Y fs A σ) : piece Y fs (rest (rest A)) σ := by
  have k : rest (rest A) = A := by
    funext i j k
    simp [rest]
  rw [k]
  exact a

end Xinghan.Joint.Pieces
