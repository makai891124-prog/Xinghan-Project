import FourteenTopCutMaximum

/-! 只须检验内割边全都从正面朝负面出去的区域。这些区域组成一个格。 -/

namespace Xinghan.Joint.TopCut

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

def front (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int) (A : V → V → Prop) :=
  ∀ f ∈ fs, ∀ x y, (x,y) ∈ sides f → ((x,y) ∈ D ∨ (y,x) ∈ D) →
    (A x y → ¬A y x → Q f = 2) ∧ (¬A x y → A y x → Q f = -2)

theorem sharp (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (P x y))
    (k : ∀ f ∈ fs, double (Q f)) (s : request Y fs P Q allSides = 0)
    (h : best Y fs D P Q 1 A) : front fs D Q A := by
  intro f i x y j e
  have g := k f i
  unfold double at g
  constructor
  · intro u r
    have l := exchange s h
    have z := forbid m d p (Or.inr rfl) l i
      (out l.1 i j (show ¬other A x y from fun f => f u)) ⟨x,y,j,e,r⟩
    omega
  intro u r
  have z := forbid m d p (Or.inl rfl) h i (out h.1 i j u) ⟨x,y,j,e,r⟩
  omega

theorem lattice (a : front fs D Q A) (b : front fs D Q B) :
    front fs D Q (meet A B) ∧ front fs D Q (join A B) := by
  constructor <;> intro f i x y j e <;>
    have p := a f i x y j e <;> have q := b f i x y j e <;>
    simp only [meet,join] <;> grind only

def checks (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (P : V → V → Int) (Q : Face V → Int) :=
  request Y fs P Q allSides = 0 ∧
    ∀ A, region fs A → front fs D Q A → request Y fs P Q A ≤ capacity D A

theorem enough (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (P x y))
    (k : ∀ f ∈ fs, double (Q f)) :
    attainable Y fs D P Q ↔ checks Y fs D P Q := by
  refine ⟨fun h => ⟨h.1,fun _ r _ => h.2 _ r⟩,fun h => ?_⟩
  obtain ⟨A,t⟩ := exists_best D p k
  have g := h.2 A t.1 (sharp m d p k h.1 t)
  refine ⟨h.1,fun B b => ?_⟩
  have l := t.2 B b
  unfold score at l
  omega

end Xinghan.Joint.TopCut
