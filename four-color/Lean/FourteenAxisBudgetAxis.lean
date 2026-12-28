import FourteenOriginMassResult

/-! 把任意平移转轴限制在一条直线上。每一根轴沿着这条线只可能改变一次符号。 -/

namespace Xinghan.Joint.AxisBudget

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open GridWindow (Camera axes)
open OriginPlane (pull scale add)
variable {a b p q : Point} {c : Camera} {x₀ y₀ r t m n : Int}
  {F : List Camera} {N k i j : Nat}

def read (c : Camera) (p : Point) : Color :=
  (decide (c.2.1 ≤ (axes c.1 p).1),decide (c.2.2 ≤ (axes c.1 p).2))

def at_time (a r t x : Int) : Bool := decide (t ≤ a + r*x)

def paid (r : Int) (z : Bool) : Nat :=
  if 0 ≤ r then (if z then 1 else 0) else (if z then 0 else 1)

theorem at_most (r : Int) (z : Bool) : paid r z ≤ 1 := by
  unfold paid
  split <;> split <;> omega

theorem forward (a : Int) (h : x₀ ≤ y₀) (r t : Int) :
    paid r (at_time a r t x₀) ≤ paid r (at_time a r t y₀) := by
  by_cases u : 0 ≤ r
  · have m := Int.mul_le_mul_of_nonneg_left h u
    simp only [paid,u,ite_true,at_time,decide_eq_true_eq]
    split <;> split <;> omega
  have m := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ -r by omega)
  rw [Int.neg_mul,Int.neg_mul] at m
  simp only [paid,u,ite_false,at_time,decide_eq_true_eq]
  split <;> split <;> omega

theorem distinguish (r : Int) {a b : Bool} (h : paid r a = paid r b) : a = b := by
  unfold paid at h
  split at h <;> cases a <;> cases b <;> simp_all

def site (a b : Point) (t : Int) := add a (scale t b)

def spent (a b : Point) (c : Camera) (t : Int) :=
  paid (axes c.1 b).1 (read c (site a b t)).1 +
    paid (axes c.1 b).2 (read c (site a b t)).2

theorem affine (a b : Point) (c : Camera) (t : Int) :
    axes c.1 (site a b t) = add (axes c.1 a) (scale t (axes c.1 b)) := by
  apply Prod.ext <;> simp only [site,axes,add,scale,pull] <;> grind only

theorem reading (a b : Point) (c : Camera) (t : Int) :
    read c (site a b t) =
    (at_time (axes c.1 a).1 (axes c.1 b).1 c.2.1 t,
     at_time (axes c.1 a).2 (axes c.1 b).2 c.2.2 t) := by
  rw [read,affine]
  simp only [at_time,add,scale,Int.mul_comm t]

theorem mono (h : x₀ ≤ y₀) (a b : Point) (c : Camera) :
    spent a b c x₀ ≤ spent a b c y₀ ∧
    (spent a b c x₀ = spent a b c y₀ → read c (site a b x₀) = read c (site a b y₀)) := by
  have u := forward (axes c.1 a).1 h (axes c.1 b).1 c.2.1
  have v := forward (axes c.1 a).2 h (axes c.1 b).2 c.2.2
  simp only [spent,reading]
  refine ⟨by omega,fun e => Prod.ext (distinguish (axes c.1 b).1 ?_) (distinguish (axes c.1 b).2 ?_)⟩
  · dsimp only
    omega
  dsimp only
  omega

theorem two (a b : Point) (c : Camera) (t : Int) : spent a b c t ≤ 2 :=
  Nat.add_le_add (at_most _ _) (at_most _ _)

end Xinghan.Joint.AxisBudget
