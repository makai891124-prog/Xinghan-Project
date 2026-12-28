import FourteenSwitchChargeMass

/-! 一张单面看这次手术，只有与共边正向或反向相接的面会改变。两张面的符号必须恰好互换。 -/

namespace Xinghan.Joint.SwitchCharge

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
variable {f : Face V} {p₁ : V → Int}

theorem local_rule (m : sheet G v Y fs) (e : inner fs x y)
    (t : FaceSwitch.adjust Y fs W U x y) (i : f ∈ fs) :
    row U f = row W f - 4 * sign (singleton f) x y := by
  have k := formula m e t (one_region m i)
  rw [one_mass m i,one_mass m i] at k
  exact k

theorem on_two (m : sheet G v Y fs)
    (a : narrow (cut G v) fs W) (b : narrow (cut G v) fs U)
    (t : FaceSwitch.adjust Y fs W U x y)
    (h : CyclicFace fs x y z) (k : CyclicFace fs y x w) :
    row W (x,y,z) = 2 ∧ row U (x,y,z) = -2 ∧
    row W (y,x,w) = -2 ∧ row U (y,x,w) = 2 := by
  obtain ⟨r,s,l⟩ := tri_edges m.shortest.1.1 h
  obtain ⟨_,u,vv⟩ := tri_edges m.shortest.1.1 k
  have i (p q : V) (n : (cut G v).edge p q) : p ≠ q := fun d => (cut G v).irr _ (d ▸ n)
  have r₁ := i _ _ r
  have s₁ := i _ _ s
  have l₁ := i _ _ l
  have u₁ := i _ _ u
  have v₁ := i _ _ vv
  have j := a.sum _ _ _ h
  have f := b.sum _ _ _ h
  have p := a.sum _ _ _ k
  have q := b.sum _ _ _ k
  have step (a b c : V) (n : CyclicFace fs a b c) :
      row U (a,b,c) = row W (a,b,c) - 4 * row (unitEdge x y) (a,b,c) := by
    rcases n with n|n|n <;> have g := t.2 _ n <;>
      simp only [row_at] at g ⊢ <;> omega
  have ac := step _ _ _ h
  have bc := step _ _ _ k
  simp only [row_at] at ac bc ⊢
  simp [unitEdge,unitOf,r₁,l₁,v₁,r₁.symm,s₁.symm,u₁.symm] at ac bc
  unfold double at j f p q
  omega

end Xinghan.Joint.SwitchCharge
