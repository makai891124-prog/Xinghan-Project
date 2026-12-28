import FourteenNineTrimResult

/-! 暂不选任何二分。只看每条内边的两侧第三点是否异色，以此计数。 -/

namespace Xinghan.Joint.ThreeMasks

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
variable {g₁ g₂ : V → Color} {r : Color → Color}
open Xinghan.Joint.Orbit (records)

noncomputable def live (fs : List (Face V)) (g : V → Color) (x y : V) : Int :=
  unitOf (∃ z w, CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ g z ≠ g w)

noncomputable def cost (fs : List (Face V)) (D : List (Edge V)) (g : V → Color) :=
  total D (live fs g)

def least (G : Graph V) (fs : List (Face V)) (D : List (Edge V)) (g : V → Color) :=
  Proper G.edge g ∧ ∀ g₁, Proper G.edge g₁ → cost fs D g ≤ cost fs D g₁

theorem actual (m : sheet G v Y fs) (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (g : V → Color) : live fs g x y = unitOf (g z ≠ g w) := by
  unfold live
  apply congrArg unitOf
  apply propext
  constructor
  · rintro ⟨a,b,i,j,k⟩
    have h := Core.one_third m.wheel m.shortest (rotate (rotate n)) (rotate (rotate i))
    have r := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate j))
    rwa [h,r]
  exact fun t => ⟨z,w,n,f,t⟩

theorem nonnegative (fs : List (Face V)) (D : List (Edge V)) (g : V → Color) :
    0 ≤ cost fs D g := by
  induction D with
  | nil => exact Int.le_refl _
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    unfold cost at *
    rw [total_cons,live,unitOf]
    split <;> omega

theorem exists_least (a : Proper G.edge g) (fs : List (Face V)) (D : List (Edge V)) :
    ∃ g₁, least G fs D g₁ := by
  let B (n : Int) := ∃ k, Proper G.edge k ∧ cost fs D k = n
  have h : ∀ n, B n → 0 ≤ n := by rintro _ ⟨_,_,rfl⟩; exact nonnegative _ _ _
  obtain ⟨_,⟨k,b,rfl⟩,t⟩ := RouteCost.least B h (show B (cost fs D g) from ⟨g,a,rfl⟩)
  exact ⟨k,b,fun _ i => t _ ⟨_,i,rfl⟩⟩

theorem same (fs : List (Face V)) (k : Function.Injective r) (g : V → Color) :
    live fs (r ∘ g) = live fs g := by
  funext x y
  simp only [live,Function.comp_apply,ne_eq,k.eq_iff]

theorem rename (h : least G fs D g) (k : Function.Injective r) :
    least G fs D (r ∘ g) := by
  refine ⟨fun _ _ e n => h.1 _ _ e (k n),fun g₁ b => ?_⟩
  rw [cost,same fs k]
  exact h.2 _ b

end Xinghan.Joint.ThreeMasks
