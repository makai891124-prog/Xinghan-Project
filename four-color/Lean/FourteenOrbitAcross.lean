import FourteenOrbitTrack

/-! 同一条首位相异的边上，校准两个端点就够。每过一面，都能确定新的第三点。 -/

namespace Xinghan.Joint.Orbit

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
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}
open Xinghan.Joint.Prescribe (fits realized)
variable {g₁ g₂ : V → Color} {b₀ b₁' t₁ t₂ : Bool}
open Xinghan.Joint.Crease (side)

theorem matched (a : Proper G.edge g) (b : Proper G.edge g₁)
    (t : first g = first g₁) (e : G.edge x y) (u : g x = g₁ x)
    (l : first g x = first g y) : g y = g₁ y := by
  have r := Repaint.steady a e l
  rw [t] at l
  have s := Repaint.steady b e l
  refine Prod.ext (congrFun t _) ?_
  change second g y = second g₁ y
  rw [r,s]
  simp only [second,u]

theorem incident (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g₁)
    (t : first g = first g₁) (n : side fs x y z) (u : g x = g₁ x)
    (l : g y = g₁ y) (h : first g x ≠ first g y) : g z = g₁ z := by
  by_cases p : first g x = first g z
  · exact matched a b t ((cut G v).symm (n.roll.roll.edge m)) u p
  have j : first g y = first g z := bit_unique h p
  exact matched a b t (n.roll.edge m) l j

theorem linked (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (n : side fs x y z) (e : first g x = first g y) : first g x ≠ first g z := by
  intro h
  have r := Repaint.steady a (n.edge m) e
  have l := Repaint.steady a ((cut G v).symm (n.roll.roll.edge m)) h
  exact a _ _ (n.roll.edge m) (Prod.ext (e.symm.trans h) (r.trans l.symm))

theorem across (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (t : first g = first g₁) (c : tracks fs g g₁)
    (n : side fs x y z) (f : side fs x y w)
    (e : first g x = first g y) (u : g z = g₁ z) : g w = g₁ w := by
  have h := twin (StripFlow.underlying m) c n f e
  have k : first g z = first g w := bit_unique (linked m a n e) (linked m a f e)
  by_cases j : g z = g w
  · exact j.symm.trans (u.trans (h.mp j))
  have l : second g z ≠ second g w := fun p => j (Prod.ext k p)
  have l₁ : second g₁ z ≠ second g₁ w := by
    rw [t] at k
    exact fun p => j (h.mpr (Prod.ext k p))
  rw [show second g z = second g₁ z from congrArg Prod.snd u] at l
  exact Prod.ext (congrFun t w) (bit_unique l l₁)

theorem propagation (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g₁)
    (t : first g = first g₁) (c : tracks fs g g₁) :
    Crease.spreads fs (fun x y z => g x = g₁ x ∧ g y = g₁ y ∧ g z = g₁ z) := by
  refine ⟨fun _ _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩,fun _ _ _ _ h => ⟨h.2.1,h.2.2,h.1⟩,?_⟩
  intro x y z w n f h
  refine ⟨h.1,h.2.1,?_⟩
  by_cases e : first g x = first g y
  · exact across m a t c n f e h.2.2
  exact incident m a b t f h.1 h.2.1 e

end Xinghan.Joint.Orbit
