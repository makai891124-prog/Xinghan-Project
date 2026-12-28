import FourteenPiecesLock

/-! 沿两份完整记录的同异关系切成两批。每批在自己的支撑内已经平衡。 -/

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

noncomputable def keep (σ τ : V → V → V → Int) := part σ (rest (delta σ τ))
noncomputable def gap (σ τ : V → V → V → Int) := part σ (delta σ τ)

theorem gap_q (a : balanced Y fs σ) (b : balanced Y fs τ) (x : V) :
    charge fs (gap σ τ) x = (charge fs τ x - charge fs σ x) % 3 :=
  potential a b x

theorem keep_q (a : balanced Y fs σ) (b : balanced Y fs τ) (x : V) :
    charge fs (keep σ τ) x = (-charge fs σ x - charge fs τ x) % 3 := by
  have p : join (keep σ τ) (gap σ τ) = σ := by
    funext i j k
    unfold join keep gap part rest
    grind only
  have e := joined fs (keep σ τ) (gap σ τ) x
  rw [p,gap_q a b] at e
  unfold charge at *
  omega

theorem section_of (a : balanced Y fs σ) (h : Clusters.consistent fs A)
    (n : Clusters.neutral Y fs σ A) : piece Y fs A (part σ A) := by
  constructor
  · intro i j k t e
    rw [part,ite_eq_left e]
    exact a.sign _ _ _ t
  · intro i j k _ e
    simp [part,e]
  · intro i j k t
    unfold part
    rw [a.agree _ _ _ t,h _ _ _ t]
  exact n

theorem split (a : balanced Y fs σ) (b : balanced Y fs τ) :
    piece Y fs (delta σ τ) (gap σ τ) ∧ piece Y fs (rest (delta σ τ)) (keep σ τ) := by
  constructor
  · apply section_of a (delta_consistent a b)
    intro x n
    rw [potential a b,b.close _ n,a.close _ n]
    rfl
  apply section_of a
  · intro i j k t
    unfold rest
    rw [delta_consistent a b _ _ _ t]
  intro x n
  change charge fs (keep σ τ) x = 0
  rw [keep_q a b,b.close _ n,a.close _ n]
  rfl

theorem both_seen (a : balanced Y fs σ) (b : balanced Y fs τ) (d : differs Y fs σ τ) :
    seen Y fs (keep σ τ) ∧ seen Y fs (gap σ τ) := by
  obtain ⟨i,p⟩ := d
  refine ⟨⟨i,?_⟩,⟨i,?_⟩⟩
  · unfold rim at *
    rw [keep_q a b]
    unfold charge at *
    omega
  unfold rim at *
  rw [gap_q a b]
  unfold charge at *
  omega

end Xinghan.Joint.Pieces
