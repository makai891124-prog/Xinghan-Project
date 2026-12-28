import FourteenSectionPlanePlane

/-! 法向量有奇有偶时，挑一个坐标就能分开这一层的所有相邻点对。 -/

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

theorem mixed (m : normal N) (k : ¬all_odd N) :
    N.2.1%2 ≠ N.2.2%2 ∨ N.1%2 ≠ N.2.2%2 := by
  unfold normal all_odd at *
  omega

theorem first (e : norm P Q % 4 = 2) (h : common N P Q) (i : parity P.1 = parity Q.1) :
    N.2.1%2 = N.2.2%2 := by
  rw [Lattice.residue] at e
  rw [Lattice.aligned] at i
  have k := test h
  rw [i,show (P.2.1-Q.2.1)%2 = 1 by omega,show (P.2.2-Q.2.2)%2 = 1 by omega] at k
  omega

theorem second (e : norm P Q % 4 = 2) (h : common N P Q)
    (i : parity P.2.1 = parity Q.2.1) : N.1%2 = N.2.2%2 := by
  rw [Lattice.residue] at e
  rw [Lattice.aligned] at i
  have k := test h
  rw [i,show (P.1-Q.1)%2 = 1 by omega,show (P.2.2-Q.2.2)%2 = 1 by omega] at k
  omega

def single (N P : Point) :=
  if N.2.1%2 = N.2.2%2 then parity P.2.1 else parity P.1

theorem separates (m : normal N) (k : ¬all_odd N)
    (e : norm P Q % 4 = 2) (h : common N P Q) : single N P ≠ single N Q := by
  have u := mixed m k
  unfold single
  split
  · rename_i v
    exact fun i => u.resolve_left (not_not.mpr v) (second e h i)
  rename_i v
  exact fun i => v (first e h i)

theorem same_pair (N : Point) :
    N.1%2 = N.2.1%2 ∨ N.1%2 = N.2.2%2 ∨ N.2.1%2 = N.2.2%2 := by omega

theorem direction (N : Point) :
    ∃ P, norm P origin % 4 = 2 ∧ prod N P % 2 = 0 := by
  rcases same_pair N with h|h|h
  · exact ⟨(1,1,0),rfl,by simp [prod]; omega⟩
  · exact ⟨(1,0,1),rfl,by simp [prod]; omega⟩
  exact ⟨(0,1,1),rfl,by simp [prod]; omega⟩

end Xinghan.Joint.SectionPlane
