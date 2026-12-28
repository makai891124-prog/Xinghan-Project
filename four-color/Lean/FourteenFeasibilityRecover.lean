import FourteenFeasibilityAnchor

/-! 有解时把三值边表只读成零与非零。每个同号内边都已强制为零。 -/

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

def erase (W : V → V → Int) (x y : V) := if W x y = 0 then (0:Int) else 1

theorem pick (m : sheet G v Y fs) (c : narrow (cut G v) fs W) :
    choice (cut G v) fs (erase W) := by
  constructor
  · intro x y _
    unfold erase
    split <;> simp
  · intro x y i
    simp [erase,c.rev _ _ i]
  intro x y z n
  obtain ⟨i,j,k⟩ := tri_edges m.shortest.1.1 n
  have a := c.bound _ _ i
  have b := c.bound _ _ j
  have e := c.bound _ _ k
  have f := c.sum _ _ _ n
  unfold small at a b e
  unfold double at f
  rw [row_at]
  unfold erase
  split <;> split <;> split <;> omega

theorem net (a : constantOn fs P) (s : ∀ f ∈ fs, row W f = charge P f)
    (n : CyclicFace fs x y z) : row W (x,y,z) = 2 * polarity (P x y) := by
  have i := a _ _ _ n
  have j := a _ _ _ (rotate n)
  rcases n with n|n|n <;> have k := s _ n <;>
    simp only [charge,row_at,i,j] at k ⊢ <;> omega

theorem marks (m : sheet G v Y fs) (d : insideList Y fs D) (a : reads fs D T P)
    (c : narrow (cut G v) fs W) (s : ∀ f ∈ fs, row W f = charge P f) :
    includes D T (erase W) := by
  intro x y i h
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  have l := (a.2 _ _ i).mpr h
  have g := net a.1 s n
  have r := net a.1 s f
  have u : polarity (P x y) = polarity (P y x) := by simp only [polarity,l]
  have k : W x y = 0 := by
    apply Classical.byContradiction
    intro k
    have e := SignCount.saturated m c n f k
    have q := (RimLock.entry m c n).1
    unfold double at q
    omega
  simp [erase,k]

theorem recover (m : sheet G v Y fs) (d : insideList Y fs D) (a : reads fs D T P)
    (h : balanced Y fs D (inlet Y i₁) P) : completion (cut G v) Y fs D T i₁ := by
  obtain ⟨W,c,t,s⟩ := (Gap.ports m d a.1 _).mp h
  refine ⟨_,pick m c,?_,marks m d a c s⟩
  intro j
  rw [← SquareStep.only t j]
  simp [erase]

end Xinghan.Joint.Feasibility
