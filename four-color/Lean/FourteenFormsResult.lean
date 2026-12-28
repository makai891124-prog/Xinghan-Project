import FourteenFormsExtend

/-! 用单边探针读回内边两侧的面值差。每条内边在面表中恰有方向相反的两份。 -/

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

theorem test_edge (m : sheet G v Y fs) (d : insideList Y fs D) (i : (x,y) ∈ D) :
    probe Y (unitEdge x y) := by
  refine ⟨(fun a b => by unfold unitEdge; omega),fun a b e => FaceSwitch.off_zero ?_⟩
  have h := excludes m d e
  unfold avoids
  grind only

theorem local_value (m : sheet G v Y fs) (d : insideList Y fs D)
    (i : (x,y) ∈ D) (P : V → V → Int) : dot D P (unitEdge x y) = P x y := by
  have e := OddFlow.edgeOf m d i
  have u : x ≠ y := fun h => (cut G v).irr _ (h ▸ e)
  have r : [(x,y)] ⊆ D := by simpa
  have h : ∀ a ∈ D, a ∉ [(x,y)] → P a.1 a.2 * unitEdge x y a.1 a.2 = 0 := by
    rintro ⟨a,b⟩ j k
    have l := FaceCuts.directed m d i
    have z : avoids x y a b := by
      simp only [List.mem_singleton,Prod.mk.injEq] at k
      unfold avoids
      grind only
    simp [FaceSwitch.off_zero z]
  unfold dot
  rw [FaceParity.restrict_sum (by simp) (FaceCuts.nodup m d) r h]
  simp [total,FaceSwitch.hit_one u]

theorem two_sides (m : sheet G v Y fs) (d : insideList Y fs D)
    (i : (x,y) ∈ D) (P : V → V → Int) :
    dot (fs.flatMap sides) P (unitEdge x y) = P x y - P y x := by
  have e := OddFlow.edgeOf m d i
  have u : x ≠ y := fun h => (cut G v).irr _ (h ▸ e)
  have r : [(x,y),(y,x)] ⊆ fs.flatMap sides := by
    obtain ⟨⟨z,t⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
    simp [CutPath.mem t,CutPath.mem f]
  have h : ∀ a ∈ fs.flatMap sides, a ∉ [(x,y),(y,x)] →
      P a.1 a.2 * unitEdge x y a.1 a.2 = 0 := by
    rintro ⟨a,b⟩ _ k
    have z : avoids x y a b := by
      simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at k
      unfold avoids
      grind only
    simp [FaceSwitch.off_zero z]
  unfold dot
  rw [FaceParity.restrict_sum (by simp [u]) (SmallControl.sides_once m.wheel m.shortest) r h]
  simp [total,unitEdge,unitOf,u,u.symm,Int.sub_eq_add_neg]

theorem dual (m : sheet G v Y fs) (d : insideList Y fs D)
    (k : vanishes Y fs (dot D T)) :
    ∃ P, constantOn fs P ∧ ∀ x y, (x,y) ∈ D → T x y % 2 = (P x y - P y x) % 2 := by
  obtain ⟨P,h,r⟩ := extend m (List.Subset.refl _) (right_sum _ _) k
  refine ⟨P,h,fun x y i => ?_⟩
  have t := r _ (test_edge m d i)
  rwa [local_value m d i,two_sides m d i] at t

end Xinghan.Joint.Forms
