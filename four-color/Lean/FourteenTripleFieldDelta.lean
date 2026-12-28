import FourteenClustersResult

/-! 任取两份面符号，差异集自动允许翻动。只在真实面上比较。 -/

namespace Xinghan.Joint.TripleField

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
open Xinghan.Joint.Clusters

def delta (σ τ : V → V → V → Int) (x y z : V) := σ x y z ≠ τ x y z

def inverse (σ : V → V → V → Int) (x y z : V) := -σ x y z

theorem agree_charge (e : ∀ x y z, CyclicFace fs x y z → σ x y z = τ x y z)
    (x : V) : charge fs σ x = charge fs τ x := by
  unfold charge
  rw [total_on (W := σ x) (T := τ x) (E := linkTable fs x)
    (fun _ _ m => e _ _ _ (mem_table.mp m))]

theorem neg_charge (fs : List (Face V)) (σ : V → V → V → Int) (x : V) :
    charge fs (inverse σ) x = (-charge fs σ x) % 3 := by
  have e : inverse σ x = fun i j => 0 - σ x i j := by
    funext i j
    simp [inverse]
  unfold charge
  rw [e,total_sub,total_zero]
  omega

theorem negate (a : balanced Y fs σ) : balanced Y fs (inverse σ) := by
  constructor
  · intro i j k t
    unfold inverse
    have := a.sign _ _ _ t
    omega
  · intro i j k t
    unfold inverse
    rw [a.agree _ _ _ t]
  intro x h
  rw [neg_charge,a.close x h]
  rfl

theorem delta_consistent (a : balanced Y fs σ) (b : balanced Y fs τ) :
    consistent fs (delta σ τ) := by
  intro i j k t
  unfold delta
  rw [a.agree _ _ _ t,b.agree _ _ _ t]

theorem exchange (a : balanced Y fs σ) (b : balanced Y fs τ)
    (t : CyclicFace fs x y z) : flip σ (delta σ τ) x y z = τ x y z := by
  have p := a.sign _ _ _ t
  have q := b.sign _ _ _ t
  unfold Clusters.flip delta
  split <;> omega

theorem exchanged (a : balanced Y fs σ) (b : balanced Y fs τ) (x : V) :
    charge fs (flip σ (delta σ τ)) x = charge fs τ x :=
  agree_charge (fun _ _ _ t => exchange a b t) x

theorem potential (a : balanced Y fs σ) (b : balanced Y fs τ) (x : V) :
    charge fs (part σ (delta σ τ)) x = (charge fs τ x - charge fs σ x) % 3 := by
  have e := exchanged a b x
  rw [flip_effect] at e
  unfold charge at *
  omega

end Xinghan.Joint.TripleField
