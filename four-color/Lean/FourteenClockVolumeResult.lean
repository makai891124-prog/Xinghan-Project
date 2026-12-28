import FourteenFourWindowsResult

/-! 取连续四个三时刻窗口，图内的整数势各自在外圈标定。六个投影总数和全部面偶的四维总数同时被外圈锁定。 -/

namespace Xinghan.Joint.ClockVolume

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

open ClockSheet (actual hit double)

open FourWindows (Window view run)

theorem outer (z : run G Y w₀ w₁ w₂ w₃ w₄ w₅)
    (a : actual G Y w₀ w₁ w₂ J₁) (b : actual G Y w₁ w₂ w₃ J₂)
    (c : actual G Y w₂ w₃ w₄ J₃) (d : actual G Y w₃ w₄ w₅ J₄) :
    rim (bundle J₁ J₂ J₃ J₄) Y = ⟨1,-2,2,1,-2,1⟩ := by
  have k := z.chain
  have e (i : Seat) : J₁ (Y i) = one (beside .t i) := by
    rw [a.2]
    change one ((trace Y w₀ i ^^ trace Y w₁ i) ^^ trace Y w₂ i) = _
    rw [k.a,k.b,k.c]
    cases i <;> rfl
  have f (i : Seat) : J₂ (Y i) = one (beside .q i) := by
    rw [b.2]
    change one ((trace Y w₁ i ^^ trace Y w₂ i) ^^ trace Y w₃ i) = _
    rw [k.b,k.c,k.d]
    cases i <;> rfl
  have g (i : Seat) : J₃ (Y i) = one (beside .s i) := by
    rw [c.2]
    change one ((trace Y w₂ i ^^ trace Y w₃ i) ^^ trace Y w₄ i) = _
    rw [k.c,k.d,k.e]
    cases i <;> rfl
  have h (i : Seat) : J₄ (Y i) = one (beside .p i) := by
    rw [d.2]
    change one ((trace Y w₃ i ^^ trace Y w₄ i) ^^ trace Y w₅ i) = _
    rw [k.d,k.e,z.finish]
    cases i <;> rfl
  rw [FourChart.lift (ω₀ := beside .t) (ω₁ := beside .q) (ω₂ := beside .s)
    (ω₃ := beside .p) e f g h]
  rfl

theorem exact (m : Surface G.edge Y fs) (z : run G Y w₀ w₁ w₂ w₃ w₄ w₅)
    (a : actual G Y w₀ w₁ w₂ J₁) (b : actual G Y w₁ w₂ w₃ J₂)
    (c : actual G Y w₂ w₃ w₄ J₃) (d : actual G Y w₃ w₄ w₅ J₄) :
    tiles (bundle J₁ J₂ J₃ J₄) fs = ⟨1,-2,2,1,-2,1⟩ ∧
    pairs (bundle J₁ J₂ J₃ J₄) fs = -1 := by
  rw [Exterior.bill,Exterior.exterior m,outer z a b c d]
  exact ⟨rfl,rfl⟩

end Xinghan.Joint.ClockVolume
