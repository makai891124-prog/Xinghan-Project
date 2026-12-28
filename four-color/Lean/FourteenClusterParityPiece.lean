import FourteenClusterParityCensus

/-! 选出一簇，从并集中扣除。整簇保持、边界保持，顶点权严格相加。 -/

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

noncomputable def piece (G : Graph V) (μ : V → Bool) (x : V) :=
  fun y => decide (zone G μ x y)

def enclosed (G : Graph V) (Y : Seat → V) (μ : V → Bool) (x : V) :=
  ∀ i, ¬zone G μ x (Y i)

theorem same_piece (e : G.edge y z) (t : μ y = μ z) :
    piece G μ x y = piece G μ x z := by
  have l : zone G μ x y ↔ zone G μ x z := by
    constructor
    · exact fun w => .step w (.inl e) (t.symm.trans w.ends)
    exact fun w => .step w (.inr e) (t.trans w.ends)
  simp [piece,l]

theorem one_piece (e : enclosed G Y μ x) : unionOf G Y μ (piece G μ x) :=
  ⟨fun _ _ k t => same_piece k t,fun i => by simp [piece,e i]⟩

theorem within (a : unionOf G Y μ h) (p : h x = true) (t : zone G μ x y) : h y = true := by
  induction t with
  | start => exact p
  | @step i j r k u ih =>
    have w := k.elim id (fun n => G.symm n)
    exact (a.1 i j w (r.ends.trans u.symm)).symm.trans ih

theorem interior (a : unionOf G Y μ h) (p : h x = true) : enclosed G Y μ x := by
  intro i r
  have e := within a p r
  rw [a.2] at e
  contradiction

def takeAway (h h₁ : V → Bool) (x : V) := h x && !h₁ x

theorem rest (a : unionOf G Y μ h) (b : unionOf G Y μ h₁) : unionOf G Y μ (takeAway h h₁) := by
  constructor
  · intro i j k e
    simp [takeAway,a.1 _ _ k e,b.1 _ _ k e]
  intro i
  simp [takeAway,a.2]

theorem divide (a : unionOf G Y μ h) (p : h x = true) (s : List V) (d : V → Int) :
    weight s d h = weight s d (piece G μ x) + weight s d (takeAway h (piece G μ x)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have l : piece G μ x i = true → h i = true := by
      intro t
      exact within a p (of_decide_eq_true t)
    unfold weight at *
    simp only [List.map_cons,List.sum_cons,takeAway] at *
    have u := Bool.eq_false_or_eq_true (piece G μ x i)
    have k := Bool.eq_false_or_eq_true (h i)
    grind only

end Xinghan.Joint.ClusterParity
