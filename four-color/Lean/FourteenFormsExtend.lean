import FourteenFormsErase

/-! 只要读数消灭所有平坦探针，它就能由逐面读数叠加出来。不需要选基或穷举。 -/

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

theorem left_sum (D : List (Edge V)) (P T W : V → V → Int) :
    dot D (fun x y => P x y + T x y) W = dot D P W + dot D T W := by
  unfold dot
  simp only [Int.add_mul,total_add]

theorem right_sum (D : List (Edge V)) (P : V → V → Int) :
    additive (dot D P) := by
  intro W U
  unfold dot
  simp only [Int.mul_add,total_add]

theorem one_row (m : sheet G v Y fs) (i : f ∈ fs) (W : V → V → Int) :
    dot (fs.flatMap sides) (hit (FaceCuts.singleton f)) W = row W f :=
  (sum_faces (one_region m i) W (List.Subset.refl _)).symm.trans (one_mass m i _)

theorem plus_one (m : sheet G v Y fs) (i : f ∈ fs)
    (h : represents Y fs P (fun W => L W - row W f)) :
    represents Y fs (fun x y => P x y + hit (FaceCuts.singleton f) x y) L := by
  constructor
  · intro x y z n
    dsimp only
    rw [h.1 _ _ _ n,same_hit (one_region m i) n]
  intro W w
  rw [left_sum,one_row m i]
  have g := h.2 W w
  dsimp only at g
  omega

theorem extend (m : sheet G v Y fs) (s : ts ⊆ fs) (l : additive L)
    (a : vanishes Y ts L) : ∃ P, represents Y fs P L := by
  induction ts generalizing L with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ _ _ _ => rfl,fun W r => ?_⟩
    have h := a W r (by intro _ t; contradiction)
    simp only [h,dot,Int.zero_mul,total_zero]
    rfl
  | cons f ts ih =>
    have t : ts ⊆ fs := fun _ i => s (List.mem_cons_of_mem _ i)
    by_cases h : vanishes Y ts L
    · exact ih t l h
    obtain ⟨P,n⟩ := ih t (subtract l f) (erase l a h)
    exact ⟨_,plus_one m (s List.mem_cons_self) n⟩

end Xinghan.Joint.Forms
