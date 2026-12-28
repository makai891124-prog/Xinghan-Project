import FourteenHeightsArrow

/-! 缺少任一方向时，沿可达集整体加一或减一就是改变该点颜色的相容实例。 -/

namespace Xinghan.Joint.Heights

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
open Xinghan.Joint.CommonEdge (compatible fromPanel)
open Xinghan.Joint.SquareStep (read same_read)
variable {q H₁ H₂ : V → Int} {R : V → V → Prop}

theorem step_slope (a : narrow G fs W) (r : ∀ x y, H₁ y - H₁ x ≤ 1)
    (t : ∀ x y, arrow G W x y → H₁ y ≤ H₁ x) : slope G W H₁ := by
  intro i j e
  have u := a.bound _ _ e
  have k := r i j
  have l : W i j = 1 → H₁ j ≤ H₁ i := fun z => t i j ⟨e,z⟩
  unfold small at u
  omega

theorem move_up (a : narrow G fs (centered p)) (t : validFaces G fs)
    (k : ¬incoming Y (arrow G (centered p)) x) :
    ∃ q, fiber G Y fs p q ∧ q x = p x + 1 := by
  let R := arrow G (centered p)
  let H (y : V) : Int := if path R y x then 1 else 0
  have b : slope G (centered p) H := by
    apply step_slope a
    · intro i j
      unfold H
      grind only
    intro i j e
    have l : path R j x → path R i x := fun h => append (.step .start e) h
    unfold H
    grind only
  have r (i : Seat) : H (Y i) = 0 := by
    have e : ¬path R (Y i) x := fun n => k ⟨i,n⟩
    simp [H,e]
  exact ⟨_,legal a t b r,by simp [move,H,path.start]⟩

theorem move_down (a : narrow G fs (centered p)) (t : validFaces G fs)
    (k : ¬outgoing Y (arrow G (centered p)) x) :
    ∃ q, fiber G Y fs p q ∧ q x = p x - 1 := by
  let R := arrow G (centered p)
  let H (y : V) : Int := if path R x y then -1 else 0
  have b : slope G (centered p) H := by
    apply step_slope a
    · intro i j
      unfold H
      grind only
    intro i j e
    have l : path R x i → path R x j := fun h => .step h e
    unfold H
    grind only
  have r (i : Seat) : H (Y i) = 0 := by
    have e : ¬path R x (Y i) := fun n => k ⟨i,n⟩
    simp [H,e]
  refine ⟨_,legal a t b r,?_⟩
  simp [move,H,path.start,Int.sub_eq_add_neg]

theorem exact (m : sheet G v Y fs) (a : narrow (cut G v) fs (centered p)) :
    fixed (cut G v) Y fs p x ↔ incoming Y (arrow (cut G v) (centered p)) x ∧
      outgoing Y (arrow (cut G v) (centered p)) x := by
  refine ⟨fun f => ⟨?_,?_⟩,fun ⟨i,j⟩ => locked m a i j⟩
  · apply Classical.byContradiction
    intro n
    obtain ⟨q,t,e⟩ := move_up a m.shortest.1.1 n
    have k := f _ t
    omega
  apply Classical.byContradiction
  intro n
  obtain ⟨q,t,e⟩ := move_down a m.shortest.1.1 n
  have k := f _ t
  omega

end Xinghan.Joint.Heights
