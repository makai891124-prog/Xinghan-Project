import FourteenAreaResult

/-! 把两个读数与方向表相连。对角边必取一，同边两侧的面通过一个共同的整数乘积比较。 -/

namespace Xinghan.Joint.Hinge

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
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis
open Xinghan.Joint.Area

structure coupled (G : Graph V) (U : V → V → Int) (p q : V → Int) : Prop where
  one : ∀ x y, G.edge x y → U x y = 2 → p x = p y
  two : ∀ x y, G.edge x y → U x y = 0 → q x = q y

theorem shade (h : layout G fs A U) (c : coupled G U p q)
    (e : G.edge x y) (t : diagonal p q x y) : U x y = 1 := by
  have u := h.ring x y
  have i : U x y ≠ 2 := fun v => t.1 (c.one _ _ e v)
  have j : U x y ≠ 0 := fun v => t.2 (c.two _ _ e v)
  omega

theorem area_sign (m : Completion.scene G s v Y fs) (h : layout (cut G v) fs A U)
    (c : coupled (cut G v) U p q) (f : CyclicFace fs x y z)
    (t : A x y z) (u : U x y = 1) :
    twice p q x y z = Axis.read U x y z * ((p y - p x)*(q y - q x)) := by
  obtain ⟨a,b,k⟩ := tri_edges m.shortest.1.1 f
  have r := (h.distinct _ _ _ f).mpr t
  have j := (h.distinct _ _ _ (rotate f)).mpr ((h.set _ _ _ f).mp t)
  have i := (h.distinct _ _ _ (rotate (rotate f))).mpr
    ((h.set _ _ _ (rotate f)).mp ((h.set _ _ _ f).mp t))
  rw [← h.edges _ _ a] at j
  rw [← h.edges _ _ b,h.edges _ _ k] at i
  have v₀ := h.ring x z
  have w := h.ring y z
  rw [formula,Axis.read,turn,u]
  by_cases e : U x z = 0
  · have l := c.one _ _ b (by omega)
    have n := c.two _ _ ((cut G v).symm k) e
    rw [e,show mid ((0 - 1) % 3) = -1 from rfl,l,← n]
    grind only
  have l := c.two _ _ b (by omega)
  have n := c.one _ _ ((cut G v).symm k) (show U x z = 2 by omega)
  rw [show U x z = 2 by omega,show mid ((2 - 1) % 3) = 1 from rfl,l,← n]
  grind only

end Xinghan.Joint.Hinge
