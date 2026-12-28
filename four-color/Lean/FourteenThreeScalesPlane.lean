import FourteenSectionPlaneResult

/-! 同一张倾斜平面换一份读数。把正交方向取成 (1,−1,0) 与 (1,1,−2)，平方长恰差一个因子三。 -/

namespace Xinghan.Joint.ThreeScales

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
open Xinghan.Joint.SectionPlane (prod)

abbrev Pair := Int × Int

def cost (A B : Pair) := Lattice.sq (A.1-B.1) + 3*Lattice.sq (A.2-B.2)

def plane : Point := (1,1,1)

def project (P : Point) : Pair := (P.1-P.2.1,P.1+P.2.1)

def place (A : Pair) : Point := (A.1+A.2,A.2-A.1,-2*A.2)

def tier (n : Nat) (d : Int) := ∃ b : Int, d = 3^n * b ∧ ¬3 ∣ b

variable {X Z : Pair}

theorem double : tier n (2*α) ↔ tier n α := by
  constructor
  · rintro ⟨b,k,j⟩
    have i : (3:Int)^n % 2 = 1 := by
      clear k
      induction n with
      | zero => rfl
      | succ n ih => rw [Int.pow_succ]; omega
    have u : (3:Int)^n * b % 2 = b%2 := by rw [Int.mul_emod,i,Int.one_mul,Int.emod_emod]
    have h : b = 2*(b/2) := by omega
    refine ⟨b/2,?_,by omega⟩
    rw [h] at k
    grind only
  rintro ⟨b,rfl,j⟩
  exact ⟨2*b,by grind only,by omega⟩

theorem pull (i : prod plane P = 0) (j : prod plane Q = 0) :
    cost (project P) (project Q) = 2 * norm P Q := by
  simp only [prod,plane] at i j
  simp only [cost,Lattice.sq,norm,project]
  grind only

theorem embed (X : Pair) : prod plane (place X) = 0 := by
  simp only [prod,plane,place]
  omega

theorem push (X Z : Pair) : norm (place X) (place Z) = 2 * cost X Z := by
  simp only [cost,Lattice.sq,norm,place]
  grind only

theorem square (h : 3 ∣ α*α) : 3 ∣ α := by
  have e : α*α % 3 = ((α % 3)*(α % 3))%3 := Int.mul_emod _ _ _
  by_cases i : α%3 = 0
  · omega
  have j : α%3 = 1 ∨ α%3 = 2 := by omega
  rcases j with j|j <;> rw [j] at e <;> omega

theorem projected : tier 0 (cost X Z) ↔ X.1%3 ≠ Z.1%3 := by
  have w : tier 0 (cost X Z) ↔ ¬3 ∣ cost X Z := by simp [tier]
  rw [w]
  unfold cost Lattice.sq
  constructor
  · intro h k
    have j : 3 ∣ X.1-Z.1 := by omega
    have b := Int.dvd_mul_of_dvd_left (c:=X.1-Z.1) j
    omega
  intro h k
  exact h (by have e := square (α:=X.1-Z.1) (by omega); omega)

end Xinghan.Joint.ThreeScales
