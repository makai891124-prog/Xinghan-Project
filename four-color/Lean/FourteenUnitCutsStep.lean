import FourteenUnitCutsBasic

/-! 去掉一条边后，若两个区域都超出余量，它们就不可能反向要求这条边。 -/

namespace Xinghan.Joint.UnitCuts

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

noncomputable def take (b : (V → V → Prop) → Int) (x y : V) (k : Int) (A : V → V → Prop) :=
  b A - k * sign A x y

theorem adjust (h : regular F b₁) (x y : V) (k : Int) : regular F (take b₁ x y k) := by
  constructor
  · intro A B a b
    have t := h.add _ _ a b
    have u := hit_add A B x y
    have v := hit_add A B y x
    unfold take sign
    grind only
  intro A a
  unfold take sign
  rw [h.rev A a,hit_other,hit_other]
  grind only

theorem opposite (d : domain F) (h : regular F b₁) (u : fits F ((x,y)::D) b₁)
    (a : F A) (b : F B) (p : capacity D A < b₁ A)
    (i : toll (meet A B) x y = 0) (j : toll (join A B) x y = 0) :
    b₁ B + 1 ≤ capacity D B := by
  have l := u _ (d.cap _ _ a b)
  have r := u _ (d.cup _ _ a b)
  have q := h.add A B a b
  have s := uncross A B D
  rw [cap_cons,i] at l
  rw [cap_cons,j] at r
  omega

theorem reduce (d : domain F) (h : regular F b₁) (u : fits F ((x,y)::D) b₁)
    (a : F A) (p : capacity D A < b₁ A) : fits F D (take b₁ x y (sign A x y)) := by
  intro B b
  have f := u _ a
  have g := u _ b
  rw [cap_cons] at f g
  have l := opposite d h u a b p
  unfold take sign hit
  unfold toll meet join at *
  grind only

theorem step (d : domain F) (h : regular F b₁) (u : fits F ((x,y)::D) b₁) :
    ∃ k, small k ∧ fits F D (take b₁ x y k) := by
  by_cases v : fits F D b₁
  · exact ⟨0,by unfold small; omega,by simpa [take, fits] using v⟩
  unfold fits at v
  simp only [Classical.not_forall] at v
  obtain ⟨A,a,p⟩ := v
  exact ⟨sign A x y,by unfold small sign hit; grind only,reduce d h u a (Int.lt_of_not_ge p)⟩

end Xinghan.Joint.UnitCuts
