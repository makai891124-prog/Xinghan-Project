import FourteenTracePriceResult

/-! 有限个模二线性条件的逐个消去。在去掉一张面后，若出现反证见证，用这一行修正读数。 -/

namespace Xinghan.Joint.Forms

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
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}

def probe (Y : Seat → V) (W : V → V → Int) :=
  (∀ x y, W y x = -W x y) ∧ ∀ x y, (x,y) ∈ border Y → W x y = 0

def additive (L : (V → V → Int) → Int) :=
  ∀ W U, L (fun x y => W x y + U x y) = L W + L U

def vanishes (Y : Seat → V) (ts : List (Face V)) (L : (V → V → Int) → Int) :=
  ∀ W, probe Y W → works ts W → L W % 2 = 0

def constantOn (fs : List (Face V)) (P : V → V → Int) :=
  ∀ x y z, CyclicFace fs x y z → P x y = P y z

def dot (D : List (Edge V)) (P W : V → V → Int) : Int :=
  total D (fun x y => P x y * W x y)

def represents (Y : Seat → V) (fs : List (Face V)) (P : V → V → Int)
    (L : (V → V → Int) → Int) :=
  constantOn fs P ∧ ∀ W, probe Y W → L W % 2 = dot (fs.flatMap sides) P W % 2

theorem row_add (W U : V → V → Int) (f : Face V) :
    row (fun x y => W x y + U x y) f = row W f + row U f :=
  total_add _ _ _

theorem combine (a : probe Y W) (b : probe Y U) :
    probe Y (fun x y => W x y + U x y) := by
  constructor
  · intro x y
    dsimp only
    rw [a.1 x y,b.1 x y]
    omega
  intro x y i
  dsimp only
  rw [a.2 _ _ i,b.2 _ _ i,Int.add_zero]

theorem subtract (l : additive L) (f : Face V) :
    additive (fun W => L W - row W f) := by
  intro W U
  dsimp only
  rw [l W U,row_add]
  omega

theorem erase (l : additive L) (a : vanishes Y (f::ts) L) (h : ¬ vanishes Y ts L) :
    vanishes Y ts (fun W => L W - row W f) := by
  unfold vanishes at h
  simp only [Classical.not_forall] at h
  obtain ⟨U,b,i,j⟩ := h
  have q : row U f % 2 ≠ 0 := by
    intro t
    apply j (a U b _)
    intro g k
    rcases List.mem_cons.mp k with rfl|r
    · exact t
    exact i _ r
  intro W c e
  dsimp only
  by_cases k : row W f % 2 = 0
  · have u := a W c (by
      intro g p
      rcases List.mem_cons.mp p with rfl|r
      · exact k
      exact e _ r)
    omega
  have r := a _ (combine b c) (by
    intro g u
    rw [row_add]
    rcases List.mem_cons.mp u with rfl|s
    · omega
    have p := i _ s
    have t := e _ s
    omega)
  rw [l U W] at r
  omega

end Xinghan.Joint.Forms
