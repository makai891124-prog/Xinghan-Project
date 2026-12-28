import FourteenRimSignalResult

/-! 一簇是同表若干三角面。内部贡献归零，恰好允许只翻动这一簇。 -/

namespace Xinghan.Joint.Clusters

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
variable {A B C : V → V → V → Prop}

def consistent (fs : List (Face V)) (A : V → V → V → Prop) :=
  ∀ x y z, CyclicFace fs x y z → (A x y z ↔ A y z x)

noncomputable def part (σ : V → V → V → Int) (A : V → V → V → Prop) (x y z : V) :=
  if A x y z then σ x y z else 0

noncomputable def flip (σ : V → V → V → Int) (A : V → V → V → Prop) (x y z : V) :=
  if A x y z then -σ x y z else σ x y z

def neutral (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int) (A : V → V → V → Prop) :=
  ∀ x, internal Y x → charge fs (part σ A) x = 0

def active (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int) (A : V → V → V → Prop) :=
  ∃ o, rim Y fs (part σ A) o ≠ 0

theorem flip_effect (fs : List (Face V)) (σ : V → V → V → Int) (A : V → V → V → Prop)
    (x : V) : charge fs (flip σ A) x = (charge fs σ x + charge fs (part σ A) x) % 3 := by
  have t : flip σ A x = fun i j => σ x i j - part σ A x i j - part σ A x i j := by
    funext i j
    unfold flip part
    split <;> omega
  unfold charge
  rw [t,total_sub,total_sub]
  omega

theorem permitted (f : balanced Y fs σ) (h : consistent fs A) :
    balanced Y fs (flip σ A) ↔ neutral Y fs σ A := by
  constructor
  · intro t x k
    have d := t.close x k
    rw [flip_effect,f.close x k] at d
    unfold charge at *
    omega
  intro n
  constructor
  · intro x y z m
    have a := f.sign _ _ _ m
    unfold flip
    split <;> omega
  · intro x y z m
    unfold flip
    rw [h x y z m,f.agree _ _ _ m]
  intro x u
  rw [flip_effect,f.close _ u,n _ u]
  rfl

structure free (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int)
    (A : V → V → V → Prop) : Prop where
  same : consistent fs A
  inside : neutral Y fs σ A
  visible : active Y fs σ A

end Xinghan.Joint.Clusters
