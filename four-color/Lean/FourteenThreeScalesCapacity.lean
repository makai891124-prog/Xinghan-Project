import FourteenThreeScalesPack

/-! 同一平面、同一距离平方，逐次剥去因子三时，每个允许深度贡献三个选择，界可达到。 -/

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

def fits (G : Graph V) (D : List Bool) :=
  ∃ p : V → Point, (∀ x, prod plane (p x) = 0) ∧
    ∀ x y, G.edge x y → allowed D (norm (p x) (p y))

theorem exact (G : Graph V) (D : List Bool) :
    fits G D ↔ uses G (3^width D) := by
  constructor
  · rintro ⟨p,i,h⟩
    refine ⟨fun x => decode D (project (p x)),fun x y e => separate ?_⟩
    rw [pull (i x) (i y),factor]
    exact h _ _ e
  rintro ⟨f,k⟩
  refine ⟨fun x => place (encode D (f x)),fun _ => embed _,fun x y e => ?_⟩
  rw [push,factor]
  exact realize D (k _ _ e)

theorem sharp (D : List Bool) : fits (Scales.complete (3^width D)) D ∧
    ∀ n, uses (Scales.complete (3^width D)) n → 3^width D ≤ n :=
  ⟨(exact _ D).mpr ⟨id,fun _ _ e => e⟩,fun _ => Scales.lower⟩

theorem one (n : Nat) :
    ∃ D, width D = 1 ∧ Scales.selected D n := by
  induction n with
  | zero => exact ⟨[true],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨D,i,j⟩ := ih
    exact ⟨false::D,i,j⟩

theorem shared (h : α ≠ 0) : ∃ n, tier n (2*α*α) := by
  induction e : α.natAbs using Nat.strongRecOn generalizing α with
  | ind n ih =>
    by_cases i : 3 ∣ α
    · obtain ⟨b,rfl⟩ := i
      have j : b ≠ 0 := fun k => h (by rw [k,Int.mul_zero])
      have k : b.natAbs < n := by
        rw [Int.natAbs_mul] at e
        change 3*b.natAbs = n at e
        have := Int.natAbs_pos.mpr j
        omega
      obtain ⟨m,u,t,r⟩ := ih _ k j rfl
      exact ⟨m+2,u,by rw [Int.pow_succ,Int.pow_succ]; grind only,r⟩
    exact ⟨0,2*α*α,by simp,fun j => i (square (by rw [Int.mul_assoc] at j; omega))⟩

end Xinghan.Joint.ThreeScales
