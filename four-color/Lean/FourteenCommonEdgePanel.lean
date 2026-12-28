import FourteenPortPairsResult

/-! 原来的 A B A C D 在模四里读成 0、2、0、3、1。两单位恰好落在第三和第五条圈边。 -/

namespace Xinghan.Joint.CommonEdge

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

noncomputable def fromPanel (g : V → Color) := centered (label ∘ Prod.swap ∘ g)

def compatible (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (Q : Face V → Int)
    (W : V → V → Int) :=
  narrow G fs W ∧ (∀ x y, (x,y) ∈ border Y → W x y = bill Y .r .t x y) ∧
    ∀ f ∈ fs, row W f = Q f

theorem apply_panel (m : sheet G v Y fs) (a : Panel G v Y l tones g) :
    compatible (cut G v) Y fs (row (fromPanel g)) (fromPanel g) := by
  have k : Proper (cut G v).edge (Prod.swap ∘ g) := by
    intro x y e h
    exact a.proper _ _ e (congrArg Prod.swap h)
  refine ⟨SquareStep.measure k m.shortest.1.1,?_,fun _ _ => rfl⟩
  have h (i : Seat) : g (Y i) = tones (Shadow.raw i) := by
    simpa only [Function.comp_apply,Shadow.at_p] using a.chart.read i
  have b (i : Seat) :
      fromPanel g (Y i) (Y (Shadow.next i)) = bill Y .r .t (Y i) (Y (Shadow.next i)) := by
    simp only [fromPanel,centered,Function.comp_apply,h,bill,coin,(CutPath.rim_inj m.wheel).eq_iff]
    cases i <;> rfl
  intro x y e
  simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b .p
  · exact b .q
  · exact b .r
  · exact b .s
  exact b .t

theorem standard (m : sheet G v Y fs) (d : insideList Y fs D) (a : Panel G v Y l tones g) :
    normal fs (row (fromPanel g)) ∧ pays Y fs D (row (fromPanel g)) .r .t := by
  obtain ⟨h,u,_⟩ := apply_panel m a
  exact (PortPairs.exact m.wheel).mpr (lower m d h u)

theorem available (m : Completion.scene G s v Y fs) (d : insideList Y fs D) :
    ∃ Q, normal fs Q ∧ pays Y fs D Q .r .t := by
  obtain ⟨g,a⟩ := (m.views .p).first
  have e : Fixed.pos Y .p = Y := by funext i; simp [Fixed.pos,Shadow.at_p]
  rw [e] at a
  exact ⟨_,standard (StripFlow.underlying m) d a⟩

end Xinghan.Joint.CommonEdge
