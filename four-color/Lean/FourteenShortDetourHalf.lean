import FourteenGrowRegionResult

/-! 除去一条共边。另一条边若在正面上取一，沿它的反向从邻面绕过，费用至多一。 -/

namespace Xinghan.Joint.ShortDetour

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

variable {R : V → V → Prop}

theorem append (a : trip R W Y x y α) (b : trip R W Y y z β) : trip R W Y x z (α+β) := by
  induction b with
  | start => simpa using a
  | step _ k ih => rw [← Int.add_assoc]; exact .step ih k
  | rim _ j ih => exact .rim ih j

theorem one_step (e : G.edge x y) (a : avoids i j x y) (W : V → V → Int) (Y : Seat → V) :
    trip (off G i j) (fee W) Y x y (fee W x y) := by
  simpa using (trip.step (R := off G i j) (C := fee W) (Y := Y) (x := x)
    (j := y) .start ⟨e,a⟩)

theorem circle (e : Core.outer Y x y) (W : V → V → Int) (G : Graph V) (i j : V) :
    trip (off G i j) (fee W) Y y x 0 := by
  have h (u v : V) (k : (u,v) ∈ border Y) : (∃ i, Y i = u) ∧ (∃ j, Y j = v) := by
    simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  obtain ⟨⟨si,rfl⟩,⟨tj,rfl⟩⟩ := e.elim (h _ _) (fun k => (h _ _ k).symm)
  exact .rim (i := tj) .start si

theorem distinct (m : sheet G v Y fs) (f : CyclicFace fs x y z) :
    x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  obtain ⟨a,b,c⟩ := tri_edges m.shortest.1.1 f
  have d (x y : V) (e : (cut G v).edge x y) : x ≠ y := fun i => (cut G v).irr _ (i ▸ e)
  exact ⟨d _ _ a,d _ _ b,d _ _ c⟩

theorem half (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (f : CyclicFace fs z x y) (u : W x y = 1)
    (k : ∀ w, w ≠ z → avoids i j y w ∧ avoids i j w x) :
    ∃ n, trip (off (cut G v) i j) (fee W) Y y x n ∧ n ≤ 1 := by
  by_cases t : Core.outer Y x y
  · exact ⟨0,circle t W _ _ _,by omega⟩
  obtain ⟨w,h,g⟩ := Core.opposite_third m.wheel m.shortest f t
  obtain ⟨e,r,s⟩ := tri_edges m.shortest.1.1 g
  have b := a.sum _ _ _ g
  have c := a.bound _ _ e
  have d := a.bound _ _ s
  have l := a.rev _ _ r
  have v₁ := a.rev _ _ e
  have v₂ := a.rev _ _ s
  obtain ⟨p,q⟩ := k w h
  refine ⟨_,append (one_step ((cut G v).symm e) p W _) (one_step ((cut G v).symm s) q W _),?_⟩
  unfold small at c d
  unfold double at b
  unfold fee
  omega

end Xinghan.Joint.ShortDetour
