import FourteenSectionPlaneOne

/-! 把模二平面内的候选点提升到真正的整点平面，同时保持三个坐标的奇偶性。 -/

namespace Xinghan.Joint.SectionPlane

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}

def lift (N A P : Point) : Point :=
  (prod N A*P.1 - prod N P*A.1, prod N A*P.2.1 - prod N P*A.2.1,
    prod N A*P.2.2 - prod N P*A.2.2)

theorem axis (h : normal N) : ∃ A, prod N A % 2 = 1 := by
  rcases h with i|i|i
  · exact ⟨(1,0,0),by simpa [prod]⟩
  · exact ⟨(0,1,0),by simpa [prod]⟩
  exact ⟨(0,0,1),by simpa [prod]⟩

theorem inside (N A P : Point) : prod N (lift N A P) = 0 := by
  simp only [lift,prod]
  grind only

theorem retain (h : prod N A % 2 = 1) (i : prod N P % 2 = 0) (x y : Int) :
    (prod N A*x - prod N P*y)%2 = x%2 := by
  have j := low (prod N A) x
  have k := low (prod N P) y
  rw [h] at j
  rw [i] at k
  omega

theorem preserve (h : prod N A % 2 = 1) (i : prod N P % 2 = 0)
    (j : prod N Q % 2 = 0) : norm (lift N A P) (lift N A Q) % 4 = norm P Q % 4 := by
  rw [Lattice.residue,Lattice.residue]
  have p := retain h i P.1 A.1
  have r := retain h i P.2.1 A.2.1
  have s := retain h i P.2.2 A.2.2
  have u := retain h j Q.1 A.1
  have w := retain h j Q.2.1 A.2.1
  have t := retain h j Q.2.2 A.2.2
  simp only [lift]
  omega

theorem tetra_low (k : all_odd N) (c : Color) : prod N (tetra c) % 2 = 0 := by
  have i := low N.1 (tetra c).1
  have j := low N.2.1 (tetra c).2.1
  have r := low N.2.2 (tetra c).2.2
  rw [k.1] at i
  rw [k.2.1] at j
  rw [k.2.2] at r
  have e : (tetra c).1%2 + (tetra c).2.1%2 + (tetra c).2.2%2 = 0 ∨
      (tetra c).1%2 + (tetra c).2.1%2 + (tetra c).2.2%2 = 2 := by
    by_cases h : c = (false,false)
    · subst c; exact .inl rfl
    have t := Lattice.residue (tetra c) (tetra (false,false))
    rw [Lattice.unit h] at t
    change 2 = ((tetra c).1-0)%2 + ((tetra c).2.1-0)%2 + ((tetra c).2.2-0)%2 at t
    omega
  unfold prod
  omega

end Xinghan.Joint.SectionPlane
