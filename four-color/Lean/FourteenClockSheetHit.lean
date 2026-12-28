import FourteenClockSheetWindow

/-! 一组坐标投影有面积，两个窗口必须同时首尾同边，并且中间两份读数在此面上拼得起来。 -/

namespace Xinghan.Joint.ClockSheet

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

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Exterior (Point Six delta minors pf volume rim tile tiles pairs)

variable {J : V → Point} {X Z : Six} {P Q R : Point}

variable {T M' N' : Point}

open FourDirections (independent sameBit)
variable {J₁ J₂ J₃ J₄ : V → Int} {ω₀ ω₁ ω₂ ω₃ : Seat → Bool}

open FourChart (bundle carries found spans)
open SquareTurn (combine compatible clean)
open TetherArea (reads tiedTo whole)
variable {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : V → Bool}
  {Q R' : V → Prop}
open Chambers (tri)

def double (J K : V → Int) (f : Face V) := Area.twice J K f.1 f.2.1 f.2.2

theorem both (e : Area.twice J₁ J₂ x y z ≠ 0) :
    changes J₁ x y z ∧ changes J₂ x y z := by
  rw [TetherArea.determinant] at e
  constructor
  · by_cases h : J₁ x = J₁ y
    · right
      intro k
      simp [h,k] at e
    exact .inl h
  by_cases h : J₂ x = J₂ y
  · right
    intro k
    simp [h,k] at e
  exact .inl h

theorem different (e : Area.twice (readOne p) (readOne q) x y z ≠ 0) :
    SquareTurn.apart p q x y := by
  by_cases h : p x = p y
  · right
    intro k
    rw [TetherArea.determinant] at e
    simp [readOne,h,k] at e
  exact .inl h

theorem edges (e : Area.twice (readOne p) (readOne q) x y z ≠ 0) :
    clean p q x y z := by
  refine ⟨different e,?_⟩
  rw [Area.rotated] at e
  refine ⟨different e,?_⟩
  rw [Area.rotated] at e
  exact different e

theorem unmask (e : (p x ^^ r x) = (p y ^^ r y))
    (f : (w₀ x ^^ w₂ x) = (w₀ y ^^ w₂ y))
    (h : SquareTurn.apart (combine p q r) (combine w₀ w₁ w₂) x y) :
    SquareTurn.apart q w₁ x y := by
  unfold SquareTurn.apart at h
  rw [MirrorFace.rewrite_x,MirrorFace.rewrite_x p q r y,
    MirrorFace.rewrite_x w₀ w₁ w₂ x,MirrorFace.rewrite_x w₀ w₁ w₂ y,e,f] at h
  exact h.imp (fun i j => i (by rw [j])) (fun i j => i (by rw [j]))

def hit (G : Graph V) (Y : Seat → V) (p q r s t u : V → Bool) (f : Face V) :=
  returnAt G Y p q r f.1 f.2.1 f.2.2 ∧ returnAt G Y s t u f.1 f.2.1 f.2.2 ∧
  clean q t f.1 f.2.1 f.2.2

theorem joined (b : compatible G p q) (c : compatible G q r)
    (u : compatible G w₀ w₁) (v' : compatible G w₁ w₂)
    (d : actual G Y p q r J₁) (d' : actual G Y w₀ w₁ w₂ J₂)
    (e : tri G f.1 f.2.1 f.2.2) (k : double J₁ J₂ f ≠ 0) :
    hit G Y p q r w₀ w₁ w₂ f := by
  obtain ⟨x,y,z⟩ := f
  change tri G x y z at e
  change Area.twice J₁ J₂ x y z ≠ 0 at k
  have h := back b c d e (both k).1
  have h' := back u v' d' e (both k).2
  rw [TetherArea.cut_face (TetherArea.follows_tied _ _ _) (TetherArea.follows_tied _ _ _)
    d.1 d'.1 e] at k
  split at k
  · have m := edges k
    refine ⟨h,h',unmask h.1.1 h'.1.1 m.1,unmask h.1.2 h'.1.2 m.2.1,?_⟩
    exact unmask (h.1.1.trans h.1.2).symm (h'.1.1.trans h'.1.2).symm m.2.2
  exact False.elim (k rfl)

end Xinghan.Joint.ClockSheet
