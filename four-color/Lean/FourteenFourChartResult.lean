import FourteenFourChartRim

/-! 从五圈上的奇数总量读出两个不共边的三角面。它们给出的四个方向模二线性无关。 -/

namespace Xinghan.Joint.FourChart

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

def along₁ (J : V → Point) (f : Face V) := delta (J f.1) (J f.2.1)

def along₂ (J : V → Point) (f : Face V) := delta (J f.1) (J f.2.2)

structure spans (J : V → Point) (f g : Face V) : Prop where
  odd : volume (tile J f) (tile J g) % 2 = 1
  separate : ∀ x y, (x,y) ∈ sides f → (x,y) ∉ sides g ∧ (y,x) ∉ sides g
  different : ∀ x y a b, (x,y) ∈ sides f → (a,b) ∈ sides g →
    ¬sameBit (delta (J x) (J y)) (delta (J a) (J b))
  free : independent (along₁ J f) (along₂ J f) (along₁ J g) (along₂ J g)

def found (J : V → Point) (fs : List (Face V)) :=
  ∃ f ∈ fs, ∃ g ∈ fs, spans J f g

theorem choose (a : pairs J fs % 2 = 1) : found J fs := by
  rw [Exterior.bill] at a
  obtain ⟨f,m,g,n,h⟩ := Exterior.exists_odd a
  exact ⟨f,m,g,n,h,fun x y => FourDirections.away h (x := x) (y := y),
    fun _ _ _ _ i j => FourDirections.distinct h i j,FourDirections.full h⟩

theorem diagonal (m : Surface G.edge Y fs) (a : trace Y p = beyond .p)
    (b : trace Y q = beyond .q) (c : trace Y r = beyond .r) (d : trace Y t = beyond .s) :
    found (bundle (readOne p) (readOne q) (readOne r) (readOne t)) fs := by
  apply choose
  rw [signed_gaps m a b c d]
  rfl

theorem side (m : Surface G.edge Y fs) (a : carries J₁ Y (beside .p))
    (b : carries J₂ Y (beside .q)) (c : carries J₃ Y (beside .r)) (d : carries J₄ Y (beside .s)) :
    found (bundle J₁ J₂ J₃ J₄) fs := by
  apply choose
  rw [signed_side m a b c d]
  rfl

end Xinghan.Joint.FourChart
