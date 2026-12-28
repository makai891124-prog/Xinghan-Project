import FourteenStripFlowSheet

/-! 在顶点上标两簇。每个跨边所在的三角面都由同一对簇覆盖。 -/

namespace Xinghan.Joint.StripFlow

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}

def cross (L M : V → Prop) (x y : V) :=
  (L x ∧ M y) ∨ (M x ∧ L y)

structure banks (fs : List (Face V)) (L M : V → Prop) : Prop where
  apart : ∀ x, L x → ¬ M x
  cover : ∀ x y z, CyclicFace fs x y z → cross L M x y → L z ∨ M z

theorem mirror (b : banks fs L M) : banks fs M L := by
  refine ⟨fun x a h => b.apart _ h a,?_⟩
  exact fun x y z f t => (b.cover x y z f t.symm).symm

def marked (fs : List (Face V)) (L M : V → Prop) (x y : V) :=
  cross L M x y ∧ ∃ z, CyclicFace fs x y z ∧ M z

noncomputable def amount (fs : List (Face V)) (L M : V → Prop) (p : V → Int) (x y : V) : Int :=
  if marked fs L M x y then p x - p y else 0

noncomputable def rimPart (L M : V → Prop) (p : V → Int) (x y : V) : Int :=
  if cross L M x y then (if M x then p x else 0) - (if M y then p y else 0) else 0

theorem reversePart (L M : V → Prop) (p : V → Int) : Crossing.skew (rimPart L M p) := by
  intro x y
  have e : cross L M x y ↔ cross L M y x := by unfold cross; grind only
  unfold rimPart
  rw [e]
  split <;> omega

theorem measure (m : sheet G v Y fs) (t : CyclicFace fs x y z) :
    amount fs L M p x y = if cross L M x y ∧ M z then p x - p y else 0 := by
  have h : (∃ w, CyclicFace fs x y w ∧ M w) ↔ M z := by
    refine ⟨fun ⟨w,f,k⟩ => ?_,fun k => ⟨_,t,k⟩⟩
    have e := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate t))
    exact e ▸ k
  unfold amount marked
  rw [h]
  grind only

end Xinghan.Joint.StripFlow
