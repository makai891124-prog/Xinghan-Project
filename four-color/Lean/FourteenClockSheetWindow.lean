import FourteenFourChartResult

/-! 每个三时刻窗口只报逐点异或。把能通到外圈的部分还原成整数势，记录其非零面差。 -/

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

def changes (J : V → Int) (x y z : V) := J x ≠ J y ∨ J y ≠ J z

def actual (G : Graph V) (Y : Seat → V) (p q r : V → Bool) (J : V → Int) :=
  reads G (tiedTo G Y (combine p q r)) (combine p q r) J ∧
    ∀ i, J (Y i) = readOne (combine p q r) (Y i)

theorem exists_actual (m : sheet G v Y fs) (p q r : V → Bool) :
    ∃ J, actual (cut G v) Y p q r J :=
  TetherArea.primitive m (TetherArea.follows_tied _ _ _) (TetherArea.starts _ _ _)

theorem held (a : reads G (tiedTo G Y p) p J₁)
    (e : tri G x y z) (k : changes J₁ x y z) :
    whole (tiedTo G Y p) x y z := by
  refine Classical.byContradiction fun h => ?_
  have u := TetherArea.off_face (TetherArea.follows_tied _ _ _) e h
  have b := (a _ _ e.1).trans u.1
  have c := (a _ _ e.2.1).trans u.2.1
  rcases k with i|i <;> omega

theorem difference (a : reads G (tiedTo G Y p) p J₁)
    (e : tri G x y z) (k : changes J₁ x y z) :
    MirrorFace.mixedAt p x y z := by
  obtain ⟨u,v',w⟩ := held a e k
  have b := (a _ _ e.1).trans (TetherArea.yes u v')
  have c := (a _ _ e.2.1).trans (TetherArea.yes v' w)
  rcases k with i|i
  · left
    intro g
    simp only [readOne,g] at b
    omega
  right
  intro g
  simp only [readOne,g] at c
  omega

def returnAt (G : Graph V) (Y : Seat → V) (p q r : V → Bool) (x y z : V) :=
  MirrorFace.equalOn p r x y z ∧ whole (tiedTo G Y (combine p q r)) x y z

theorem back (b : compatible G p q) (c : compatible G q r) (d : actual G Y p q r J₁)
    (e : tri G x y z) (k : changes J₁ x y z) :
    returnAt G Y p q r x y z := by
  have h := SquareTurn.localize b e
  have u := SquareTurn.localize c e
  refine ⟨MirrorFace.sync (SquareTurn.varies h) (SquareTurn.varies (SquareTurn.symm u)) ?_,
    held d.1 e k⟩
  intro f
  have m := SquareTurn.constant h f u
  exact (difference d.1 e k).elim (fun i => i m.1) (fun i => i m.2)

end Xinghan.Joint.ClockSheet
