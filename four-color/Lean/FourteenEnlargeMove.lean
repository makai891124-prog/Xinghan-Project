import FourteenLeastMarkResult

/-! 把任意可行边表翻成逐面标价。删去符合奇偶的标记后，原表每条零边和非零边的所在仍可逐条保留。 -/

namespace Xinghan.Joint.Enlarge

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

noncomputable def color (fs : List (Face V)) (W : V → V → Int) (x y : V) :=
  if SignCount.spin fs W x y = 2 then (0 : Int) else 1

def marks (P : V → V → Int) (x y : V) :=
  if P x y % 2 = P y x % 2 then (1 : Int) else 0

theorem recorded (t : constantOn fs P) : reads fs D (marks P) P := by
  refine ⟨t,fun x y _ => ?_⟩
  unfold marks
  split <;> omega

theorem measured (m : sheet G v Y fs) (a : narrow (cut G v) fs W) :
    constantOn fs (color fs W) ∧ ∀ f ∈ fs, row W f = charge (color fs W) f := by
  constructor
  · intro x y z n
    have k : row W (x,y,z) = row W (y,z,x) := by rw [row_at,row_at]; omega
    simp only [color,SignCount.side m n,SignCount.side m (rotate n),k]
  rintro ⟨x,y,z⟩ i
  have t : CyclicFace fs x y z := .inl i
  have l := (RimLock.entry m a t).1
  simp only [charge,polarity,color,SignCount.side m t]
  unfold double at l
  split <;> split <;> omega

theorem move (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : reads fs D M P₂) (l : contained D M T)
    (a : narrow (cut G v) fs W) (h : ∀ f ∈ fs, row W f = charge P f) :
    ∃ U, narrow (cut G v) fs U ∧ (∀ f ∈ fs, row U f = charge P₂ f) ∧
      ∀ x y, (cut G v).edge x y → (U x y = 0 ↔ W x y = 0) := by
  have e := Feasibility.pick m a
  have g := Feasibility.marks m d r a h
  obtain ⟨μ,u⟩ := Slots.lift m e
  have k := Slots.two_values m e u
  have j (x y : V) (i : (cut G v).edge x y) : (W x y = 0 ↔ μ x = μ y) := by
    simpa [Feasibility.erase] using u _ _ i
  have n : Prescribe.fits D M μ := fun x y i b =>
    (u _ _ (OddFlow.edgeOf m d i)).mp (g _ _ i (l _ _ i b))
  refine ⟨_,Prescribe.legal m d t n k,?_,fun x y i =>
    (Prescribe.zero m d t n i).trans (j x y i).symm⟩
  rintro ⟨x,y,z⟩ i
  exact Prescribe.net m d t n k (.inl i)

end Xinghan.Joint.Enlarge
