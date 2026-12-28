import FourteenPiecesSingle

/-! 若第二批面有另一种读数，具体的正向或反向填回必有一份直接开门。 -/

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

theorem change_right (q : rim Y fs τ ≠ rim Y fs θ) (σ : V → V → V → Int) :
    rim Y fs (join σ τ) ≠ rim Y fs (join σ θ) := by
  intro e
  apply q
  funext i
  have h := congrFun e i
  simp only [rim,joined] at h
  unfold rim charge
  unfold charge at h
  omega

theorem retry (m : Completion.scene G s v Y fs) (a : piece Y fs A σ)
    (t : values (rim Y fs σ) o 2 2 2 0 0) (u : values (rim Y fs τ) o 1 0 2 1 2)
    (d : piece Y fs (rest A) θ) (p : rim Y fs τ ≠ rim Y fs θ)
    (r : ¬opposite (rim Y fs τ) (rim Y fs θ)) :
    gates (rim Y fs (join σ θ)) ∨ gates (rim Y fs (join σ (inverse θ))) := by
  apply Classical.byContradiction
  intro no
  have x := single_run m (fill a d) (fun h => no (.inl h))
  have y := single_run m (fill a d.opposite) (fun h => no (.inr h))
  have w : rim Y fs τ ≠ rim Y fs (inverse θ) := by
    intro e
    apply r
    intro i
    rw [e]
    unfold rim
    rw [neg_charge]
    omega
  obtain ⟨q,v⟩ := plus_pair t u
  have k : square (rim Y fs (join σ τ)) (rim Y fs (join σ θ))
      (rim Y fs (join σ (inverse θ))) (rim Y fs (join σ (inverse τ))) := by
    intro i
    simp only [rim,joined,neg_charge]
    omega
  have h := (antipodal k q x y v (change_right p σ) (change_right w σ)).1 o
  have e := t.1
  simp only [rim,joined,neg_charge] at h e
  omega

theorem zero_changed (m : Completion.scene G s v Y fs) (a : piece Y fs A σ)
    (t : values (rim Y fs σ) o 2 2 2 0 0) (u : values (rim Y fs τ) o 1 0 2 1 2)
    (d : piece Y fs (rest A) θ)
    (h : ∃ i, ¬(rim Y fs τ i = 0 ↔ rim Y fs θ i = 0)) :
    gates (rim Y fs (join σ θ)) ∨ gates (rim Y fs (join σ (inverse θ))) := by
  obtain ⟨i,n⟩ := h
  apply retry m a t u d
  · exact fun e => n (by rw [e])
  intro q
  have w := q i
  unfold rim charge at *
  omega

end Xinghan.Joint.Pieces
