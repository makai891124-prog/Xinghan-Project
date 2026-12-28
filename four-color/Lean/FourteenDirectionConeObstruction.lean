import FourteenDirectionConePlane

/-! 三个向量围住原点，或四个向量从相反的两边夹住方向时，不存在可用的非零转轴。 -/

namespace Xinghan.Joint.DirectionCone

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (area dot norm)
variable {p q r s₀ t b u₀ : Point} {L D : List Point}

theorem first_zero {a c d t w z : Int}
    (u : 0 ≤ a) (v : 0 ≤ c) (k : 0 ≤ d) (h : 0 < t)
    (m : 0 ≤ w) (n : 0 ≤ z) (e : a*t+c*w+d*z = 0) : a = 0 := by
  have i := Int.mul_nonneg v m
  have j := Int.mul_nonneg k n
  by_cases y : 0 < a
  · have s := Int.mul_pos y h
    omega
  omega

theorem independent (x : 0 < area p q) (a : dot b p = 0) (d : dot b q = 0) :
    b = (0,0) := by
  have e : area p q * b.1 = dot b p * q.2 - dot b q * p.2 := by
    simp only [area,dot]; grind only
  have f : area p q * b.2 = dot b q * p.1 - dot b p * q.1 := by
    simp only [area,dot]; grind only
  rw [a,d,Int.zero_mul,Int.zero_mul,Int.sub_zero] at e f
  have u {a c : Int} : area p q * a = area p q * c → a = c :=
    Int.eq_of_mul_eq_mul_left (show area p q ≠ 0 by omega)
  exact Prod.ext (u (e.trans (Int.mul_zero _).symm)) (u (f.trans (Int.mul_zero _).symm))

def blocked (p q r s₀ : Point) :=
  0 < area p q ∧ 0 < area q r ∧ 0 ≤ area r p ∧ 0 < area s₀ p

theorem impossible (u : blocked p q r s₀)
    (k : 0 ≤ dot b p) (a : 0 ≤ dot b q) (d : 0 ≤ dot b r) (e : 0 ≤ dot b s₀) :
    b = (0,0) := by
  obtain ⟨h,m,n,t⟩ := u
  have z := first_zero k a d m n (Int.le_of_lt h) (triple p q r b)
  have j := triple q s₀ p b
  rw [z,Int.zero_mul,Int.add_zero] at j
  exact independent h z (first_zero a e (Int.le_refl 0) t (Int.le_of_lt h)
    (Int.le_refl 0) (by rw [Int.zero_mul,Int.add_zero]; exact j))

theorem absent (u : blocked p q r s₀) (a : p ∈ L) (d : q ∈ L) (e : r ∈ L)
    (t : s₀ ∈ L) : ¬possible L := by
  rintro ⟨b,h,k⟩
  exact h (impossible u (k _ a) (k _ d) (k _ e) (k _ t))

end Xinghan.Joint.DirectionCone
