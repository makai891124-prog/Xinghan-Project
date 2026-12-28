import FourteenPrescribeRestore

/-! 先指定首位和每条内边的标记，再还原一份真实着色。所有指定必须逐点、逐边成立。 -/

namespace Xinghan.Joint.Prescribe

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

def realized (G : Graph V) (fs : List (Face V)) (D : List (Edge V))
    (T : V → V → Int) (μ : V → Bool) :=
  ∃ g, Proper G.edge g ∧ first g = μ ∧
    ∀ x y, (x,y) ∈ D → (OddFlow.current fs g x y ≠ 0 ↔ T x y % 2 = 1)

theorem zero (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (t : fits D T μ) (e : (cut G v).edge x y) :
    field Y D P μ x y = 0 ↔ μ x = μ y := by
  have h (i j : V) (l : (i,j) ∈ fs.flatMap sides) :
      field Y D P μ i j = 0 ↔ μ i = μ j := by
    obtain ⟨z,n⟩ := side_hit l
    rw [agrees m d r t n]
    unfold put polarity
    split
    · next b => exact iff_of_true rfl b
    next b =>
      rw [iff_false_intro b]
      split <;> simp
  obtain ⟨f,u,i|i⟩ := (m.edges x y).mpr e
  · exact h _ _ (List.mem_flatMap.mpr ⟨f,u,i⟩)
  have l := h y x (List.mem_flatMap.mpr ⟨f,u,i⟩)
  have z : field Y D P μ y x = -field Y D P μ x y := reverses m d _ _ x y
  rw [z] at l
  grind only

theorem row_eq (m : sheet G v Y fs) (n : CyclicFace fs x y z)
    (h : ∀ x y, (cut G v).edge x y → W x y = U x y) :
    SignCount.spin fs U x y = row W (x,y,z) := by
  obtain ⟨i,j,k⟩ := tri_edges m.shortest.1.1 n
  rw [SignCount.side m n,row_at,row_at,h _ _ i,h _ _ j,h _ _ k]

theorem produce (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (t : fits D T μ) (a : thin fs μ) : realized (cut G v) fs D T μ := by
  obtain ⟨g,b,h,l⟩ := restore m (legal m d r t a) (fun _ _ e => zero m d r t e)
  refine ⟨g,b,h,fun x y i => ?_⟩
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  rw [← JointMark.same m b n f,row_eq m n l,row_eq m f l,net m d r t a n,
    net m d r t a f,← r.2 _ _ i]
  unfold polarity
  split <;> split <;> omega

end Xinghan.Joint.Prescribe
