import FourteenScalesResult

/-! 平面只由一个法向量给出。把公共平移消去以后，降一层仍有相同的法向量。 -/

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

def prod (N P : Point) :=
  N.1*P.1 + N.2.1*P.2.1 + N.2.2*P.2.2

def common (N P Q : Point) := prod N P = prod N Q

def normal (N : Point) :=
  N.1 % 2 = 1 ∨ N.2.1 % 2 = 1 ∨ N.2.2 % 2 = 1

def all_odd (N : Point) :=
  N.1 % 2 = 1 ∧ N.2.1 % 2 = 1 ∧ N.2.2 % 2 = 1

def fits (G : Graph V) (N : Point) (D : List Bool) :=
  ∃ p : V → Point, (∀ x, prod N (p x) = 0) ∧ ∀ x y, G.edge x y →
    admissible D (norm (p x) (p y))

theorem subtract (N P Q : Point) :
    prod N P - prod N Q = N.1*(P.1-Q.1) +
      N.2.1*(P.2.1-Q.2.1) + N.2.2*(P.2.2-Q.2.2) := by
  unfold prod
  grind only

theorem stay (h : common N P Q) (u : norm P Q % 4 = 0) :
    common N (drop P) (drop Q) := by
  obtain ⟨i,j,k⟩ := Lattice.reduce u
  have e : prod N P - prod N Q = 2*(prod N (drop P)-prod N (drop Q)) := by
    rw [subtract,subtract,i,j,k]
    grind only
  unfold common at *
  omega

theorem keep (a : prod N P = 0) (b : prod N Q = 0) : prod N (push P Q) = 0 := by
  simp only [prod,push] at *
  grind only

theorem origin_zero (N : Point) : prod N origin = 0 := by simp [prod,origin]

theorem low (α β : Int) : (α*β)%2 = (α%2)*(β%2) := by
  rw [Int.mul_emod]
  have h : α%2 = 0 ∨ α%2 = 1 := by omega
  rcases h with t|t
  · rw [t]; simp
  rw [t,Int.one_mul,Int.emod_emod]

theorem test (h : common N P Q) :
    (N.1%2*((P.1-Q.1)%2) + N.2.1%2*((P.2.1-Q.2.1)%2) +
      N.2.2%2*((P.2.2-Q.2.2)%2))%2 = 0 := by
  rw [← low,← low,← low]
  have i := subtract N P Q
  unfold common at h
  omega

end Xinghan.Joint.SectionPlane
