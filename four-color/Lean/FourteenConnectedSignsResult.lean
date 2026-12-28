import FourteenConnectedSignsActive

/-! 可以要求所有面只跨异号边就连通。这项加强不改变一般四色命题。 -/

namespace Xinghan.Joint.ConnectedSigns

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
open Xinghan.Joint.Feasibility (anchor passes)
variable {M N : V → V → Int}
open Xinghan.Joint.Detach (unbroken contained size)
variable {P₂ : V → V → Int}
open Xinghan.Joint.SignCount (exterior)
open Xinghan.Joint.Enlarge (marks dominates)

def linked (fs : List (Face V)) (D : List (Edge V)) (P : V → V → Int) :=
  ∀ A, region fs A →
    (∀ x y, (x,y) ∈ D → P x y % 2 ≠ P y x % 2 → (A x y ↔ A y x)) →
      SingleFrame.crosses D A

def goal (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) :=
  ∃ i P, constantOn fs P ∧ linked fs D P ∧ balanced Y fs D (inlet Y i) P

theorem connected (r : reads fs D T P) (h : unbroken fs D T) : linked fs D P := by
  intro A a e
  apply h _ a
  intro x y i q
  exact e x y i (fun b => by have j := (r.2 _ _ i).mp b; omega)

theorem reduce (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : routes fs Y D T) (a : passes Y fs D T i₁) :
    ∃ M P, contained D M T ∧ reads fs D M P ∧ linked fs D P ∧
      balanced Y fs D (inlet Y i₁) P := by
  obtain ⟨M,t,h,j⟩ := Detach.trim m d r
  obtain ⟨P,p,k⟩ := SingleFrame.normalize m d t (Y i₁) (Y (Shadow.next i₁)) 0
  exact ⟨M,P,h,p,connected p j,Detach.holds m d r t h a P p k⟩

theorem equivalence (m : sheet G v Y fs) (d : insideList Y fs D) :
    Colorable G.edge ↔ goal Y fs D := by
  constructor
  · intro k
    obtain ⟨T,i,r,a⟩ := (Feasibility.criterion m d).mp k
    obtain ⟨_,P,_,p,h,b⟩ := reduce m d r a
    exact ⟨i,P,p.1,h,b⟩
  rintro ⟨_,P,p,_,b⟩
  obtain ⟨W,u,h,_⟩ := (Gap.ports m d p _).mp b
  exact SquareStep.backward m u h

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → ∀ D, insideList Y fs D → goal Y fs D

theorem four_iff_connected : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m D d
    apply (equivalence (StripFlow.underlying m) d).mp
    exact (double_iff m.wheel.rim rfl).mp (h V G s v Y fs m)
  intro h V G s v Y fs m
  obtain ⟨D,d⟩ := m.shortest.1.2
  apply (double_iff m.wheel.rim rfl).mpr
  exact (equivalence (StripFlow.underlying m) d).mpr (h V G s v Y fs m D d)

end Xinghan.Joint.ConnectedSigns
