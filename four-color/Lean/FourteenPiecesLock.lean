import FourteenPiecesAdd

/-! 两个独立部分拼接出四份真场。只要另一半在边界可见，这一半所有内部实现只准整体反号。 -/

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

def seen (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int) :=
  ∃ i, rim Y fs σ i ≠ 0

theorem square_add (Y : Seat → V) (fs : List (Face V)) (σ τ ρ : V → V → V → Int) :
    square (rim Y fs (join σ τ)) (rim Y fs (join σ (inverse τ)))
      (rim Y fs (join ρ τ)) (rim Y fs (join ρ (inverse τ))) := by
  intro i
  simp only [rim,joined,neg_charge]
  omega

theorem visible_right (b : seen Y fs τ) (σ : V → V → V → Int) :
    rim Y fs (join σ τ) ≠ rim Y fs (join σ (inverse τ)) := by
  intro h
  obtain ⟨i,u⟩ := b
  have p := congrFun h i
  simp only [rim,joined,neg_charge] at p
  unfold rim charge at u
  unfold charge at p
  omega

theorem visible_left (d : rim Y fs σ ≠ rim Y fs ρ) (τ : V → V → V → Int) :
    rim Y fs (join σ τ) ≠ rim Y fs (join ρ τ) := by
  intro h
  apply d
  funext i
  have p := congrFun h i
  simp only [rim,joined] at p
  unfold rim charge
  unfold charge at p
  omega

theorem rigid_piece (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs A σ) (b : piece Y fs (rest A) τ) (t : seen Y fs τ)
    (c : piece Y fs A ρ) :
    rim Y fs σ = rim Y fs ρ ∨ opposite (rim Y fs σ) (rim Y fs ρ) := by
  by_cases u : rim Y fs σ = rim Y fs ρ
  · exact .inl u
  have r := antipodal (square_add Y fs σ τ ρ)
    (single_zero m bad (fill a b)) (single_zero m bad (fill a b.opposite))
    (single_zero m bad (fill c b)) (single_zero m bad (fill c b.opposite))
    (visible_right t σ) (visible_left u τ)
  right
  intro i
  have k := r.1 i
  simp only [rim,joined,neg_charge] at k
  unfold rim
  omega

theorem rigid_other (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs A σ) (b : piece Y fs (rest A) τ) (t : seen Y fs σ)
    (d : piece Y fs (rest A) θ) :
    rim Y fs τ = rim Y fs θ ∨ opposite (rim Y fs τ) (rim Y fs θ) :=
  rigid_piece m bad b a.rest_rest t d

end Xinghan.Joint.Pieces
