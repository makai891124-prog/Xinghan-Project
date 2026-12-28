import FourteenFeasibilityRecover

/-! 给定标记和五圈位置，只需校准一次。精确的补全判据只剩逐面差值及朝向一致区域上的加法。 -/

namespace Xinghan.Joint.Feasibility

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
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}
open Xinghan.Joint.TopCut (front checks saturates paid)
open Xinghan.Joint.Prescribe (polarity)
open Xinghan.Joint.Gap (charge balanced)

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : reads fs D T P) (k : anchor Y i₁ P) :
    completion (cut G v) Y fs D T i₁ ↔ balanced Y fs D (inlet Y i₁) P :=
  ⟨enough m d a k,recover m d a⟩

def passes (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (T : V → V → Int)
    (i : Seat) := ∀ P, reads fs D T P → anchor Y i P → balanced Y fs D (inlet Y i) P

theorem position (m : sheet G v Y fs) (d : insideList Y fs D) :
    (∃ μ, lone Y i₁ μ ∧ realized (cut G v) fs D T μ) ↔
      routes fs Y D T ∧ passes Y fs D T i₁ := by
  rw [Slots.witness m d]
  refine and_congr_right (fun r => ?_)
  constructor
  · intro c P t a
    exact enough m d t a c
  intro h
  obtain ⟨P,t,a⟩ := SingleFrame.normalize m d r (Y i₁) (Y (Shadow.next i₁)) 0
  exact recover m d t (h P t a)

theorem criterion (m : sheet G v Y fs) (d : insideList Y fs D) :
    Colorable G.edge ↔ ∃ T i, routes fs Y D T ∧ passes Y fs D T i := by
  rw [Slots.exact m d]
  apply exists_congr
  intro T
  apply exists_congr
  intro i
  exact (Slots.witness m d).symm.trans (position m d)

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    ∀ D, insideList Y fs D → ∃ T i, routes fs Y D T ∧ passes Y fs D T i

theorem four_iff_gap : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m D d
    apply (criterion (StripFlow.underlying m) d).mp
    exact (double_iff m.wheel.rim rfl).mp (h V G s v Y fs m)
  intro h V G s v Y fs m
  obtain ⟨D,d⟩ := m.shortest.1.2
  apply (double_iff m.wheel.rim rfl).mpr
  exact (criterion (StripFlow.underlying m) d).mpr (h V G s v Y fs m D d)

end Xinghan.Joint.Feasibility
