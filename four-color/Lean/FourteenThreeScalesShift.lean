import FourteenThreeScalesPlane

/-! 下移一层时交换两根轴，再把原第一轴除以三。逆向只在新的第一轴写一位。 -/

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
variable {X Z : Pair}

def lower (X : Pair) : Pair := (X.2,X.1/3)

def raise (X : Pair) (a : Int) : Pair := (a+3*X.2,X.1)

def digit (X : Pair) : Fin 3 := ⟨(X.1%3).toNat,by omega⟩

theorem read (h : tier 0 (cost X Z)) : digit X ≠ digit Z := by
  intro e
  have i := congrArg Fin.val e
  simp only [digit] at i
  exact projected.mp h (by omega)

theorem drop_cost (h : 3 ∣ cost X Z) : cost X Z = 3 * cost (lower X) (lower Z) := by
  have u : ¬tier 0 (cost X Z) := by simp [tier,h]
  have j : X.1 % 3 = Z.1 % 3 := Classical.byContradiction fun e => u (projected.mpr e)
  have q : X.1-Z.1 = 3*(X.1/3-Z.1/3) := by omega
  simp only [cost,lower,Lattice.sq]
  rw [q]
  grind only

theorem descend (h : tier (n+1) (cost X Z)) :
    3 ∣ cost X Z ∧ tier n (cost (lower X) (lower Z)) := by
  obtain ⟨b,t,r⟩ := h
  rw [Int.pow_succ] at t
  have k : cost X Z = 3*(3^n*b) := by rw [t]; grind only
  have i : 3 ∣ cost X Z := ⟨_,k⟩
  rw [drop_cost i] at k
  exact ⟨i,b,Int.eq_of_mul_eq_mul_left (by omega) k,r⟩

theorem raise_cost (X Z : Pair) (α : Int) :
    cost (raise X α) (raise Z α) = 3 * cost X Z := by
  simp only [cost,raise,Lattice.sq]
  grind only

theorem ascend (h : tier n (cost X Z)) (α : Int) :
    tier (n+1) (cost (raise X α) (raise Z α)) := by
  obtain ⟨b,t,k⟩ := h
  rw [raise_cost,t]
  exact ⟨b,by rw [Int.pow_succ]; grind only,k⟩

theorem start {a b : Fin 3} (e : a ≠ b) :
    tier 0 (cost (raise X a.val) (raise Z b.val)) := by
  apply projected.mpr
  simp only [raise]
  exact fun j => e (Fin.ext (by omega))

def allowed (D : List Bool) (v : Int) := ∃ n, Scales.selected D n ∧ tier n v

theorem shift {b : Bool} (h : allowed D (cost X Z)) (α : Int) :
    allowed (b::D) (cost (raise X α) (raise Z α)) := by
  obtain ⟨n,t,k⟩ := h
  exact ⟨n+1,t,ascend k α⟩

theorem factor : allowed D (2*α) ↔ allowed D α := by simp only [allowed,double]

end Xinghan.Joint.ThreeScales
