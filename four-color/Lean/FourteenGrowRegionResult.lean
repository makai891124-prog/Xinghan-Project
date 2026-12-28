import FourteenGrowRegionMaximum

/-! 在所有标准边表中选最小区域尽可能大的一份。整族共用的两条迹上的每条边，都必须有费用至多二的绕行。 -/

namespace Xinghan.Joint.GrowRegion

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
open Xinghan.Joint.FaceSwitch (bounded_at cost frame edge_out off_zero hit_one adjust)
open Xinghan.Joint.PortReach (reached)

theorem owns (c : compatible G Y fs Q W) : standard G Y fs W :=
  ⟨c.1,c.2.1,fun _ _ => rfl⟩

theorem shares (c : compatible G Y fs Q W) (t : core fs D Q A) :
    core fs D (row W) A := by
  have e (B : V → V → Prop) : full fs D (row W) B ↔ full fs D Q B := by
    unfold full need
    rw [CommonEdge.field_mass c]
  exact ⟨(e _).mpr t.1,fun x y i n B k => t.2 x y i n B ((e _).mp k)⟩

theorem transfer (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : maximal (cut G v) Y fs D W) (c : compatible (cut G v) Y fs (row W) U) :
    maximal (cut G v) Y fs D U := by
  have t := PortReach.least m d a.1
  have h := PortReach.least m d c
  refine ⟨owns c,fun P p => ?_⟩
  have k := order (A := reached Y fs D W) (B := reached Y fs D U) (D := fs.flatMap sides)
    (fun i j e l => t.2 i j e l _ h.1)
  exact Int.le_trans k (a.2 P p)

theorem whole_family (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : maximal (cut G v) Y fs D W) (h : core fs D (row W) A)
    (s : cutSide D A x y) (c : compatible (cut G v) Y fs (row W) U) :
    U x y = 1 ∧ bypass (cut G v) Y U x y :=
  ⟨CommonEdge.forced m d h.1 s c,all_short m d (transfer m d a c) (shares c h) s⟩

def familyBypass (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (W : V → V → Int) (A : V → V → Prop) :=
  ∀ x y, cutSide D A x y → ∀ U, compatible G Y fs (row W) U →
    U x y = 1 ∧ bypass G Y U x y

theorem obstruction (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (bad : ¬Colorable G.edge) :
    ∃ W A, maximal (cut G v) Y fs D W ∧ core fs D (row W) A ∧
      (holds Y A .r ∧ holds Y A .t ∧ ¬holds Y A .s ∧ (¬holds Y A .p ∨ ¬holds Y A .q)) ∧
      TwoTrails.fixedPair (cut G v) Y fs (row W) A ∧
      familyBypass (cut G v) Y fs D W A := by
  have t := StripFlow.underlying m
  obtain ⟨Q,h,k⟩ := CommonEdge.available m d
  obtain ⟨Z,l,p,u⟩ := PortPairs.realize t d h (by simp) k
  have b : compatible (cut G v) Y fs Q Z := ⟨l,p,u⟩
  obtain ⟨W,a⟩ := exists_max (owns b) D
  obtain ⟨j,r⟩ := PortReach.base t d a.1
  have c := PortReach.least t d a.1
  exact ⟨W,_,a,c,PortPairs.support t d j r bad c,TwoTrails.locked t d j r bad c,
    fun _ _ e _ n => whole_family t d a c e n⟩

end Xinghan.Joint.GrowRegion
