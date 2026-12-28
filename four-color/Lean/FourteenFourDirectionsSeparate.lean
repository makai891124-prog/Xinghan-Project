import FourteenFourDirectionsRank

/-! 两个三角面若在任意两条边上读到同一四维变化向量模二，行列式必偶。由此也排除任何共边。 -/

namespace Xinghan.Joint.FourDirections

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

def sameBit (P Q : Point) :=
  P.a % 2 = Q.a % 2 ∧ P.b % 2 = Q.b % 2 ∧ P.c % 2 = Q.c % 2 ∧ P.d % 2 = Q.d % 2

theorem side (J : V → Point) (h : (x,y) ∈ Xinghan.Ten.sides f) :
    ∃ z, tile J f = minors (delta (J x) (J y)) (delta (J x) (J z)) := by
  obtain ⟨a,b,c⟩ := f
  simp only [Xinghan.Ten.sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨c,rfl⟩
  · exact ⟨a,Exterior.shift _ _ _⟩
  exact ⟨b,(Exterior.shift _ _ _).symm⟩

theorem separate (a : det P Q R T % 2 = 1) : ¬sameBit P R := by
  rintro ⟨h,i,j,k⟩
  let w : Point := ⟨(P.a-R.a)/2,(P.b-R.b)/2,(P.c-R.c)/2,(P.d-R.d)/2⟩
  have e : stack 1 0 (-1) 0 P Q R T = scale 2 w := by
    simp only [stack,plus,scale,w,Point.mk.injEq]
    omega
  have t := (full a _ _ _ _ _ e).1
  omega

theorem distinct (o : volume (tile J f) (tile J g) % 2 = 1)
    (h : (x,y) ∈ Xinghan.Ten.sides f) (k : (a,b) ∈ Xinghan.Ten.sides g) :
    ¬sameBit (delta (J x) (J y)) (delta (J a) (J b)) := by
  obtain ⟨z,i⟩ := side J h
  obtain ⟨c,j⟩ := side J k
  rw [i,j] at o
  exact separate (Q := delta (J x) (J z)) (T := delta (J a) (J c)) o

theorem away (o : volume (tile J f) (tile J g) % 2 = 1) (h : (x,y) ∈ Xinghan.Ten.sides f) :
    (x,y) ∉ Xinghan.Ten.sides g ∧ (y,x) ∉ Xinghan.Ten.sides g := by
  constructor
  · exact fun i => distinct o h i ⟨rfl,rfl,rfl,rfl⟩
  intro i
  apply distinct o h i
  simp only [sameBit,delta]
  omega

end Xinghan.Joint.FourDirections
