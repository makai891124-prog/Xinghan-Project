import FourteenContourResult

/-! 每条边双向对应。三角面上恰有一次居中，另外两次在同一方向。 -/

namespace Xinghan.Joint.LocalPosition

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

open OriginAtlas (Space joined aligned coherent cluster)

open OriginWalk (Positions Trace returns paired base sources start carries)
variable {P : Positions G}

open OriginTurn (Sum flat edge charge)
open Xinghan.Ten (Face)
open Xinghan.Shadow (Seat)
variable {Y : Seat → V} {fs : List (Face V)} {H : V → V → Int} {b₀ : V → Int}

variable {a₀ a₁ a₂ : Place}

def condition (a b c : Place) :=
  (a = .middle ∧ b = c ∧ b ≠ .middle) ∨
  (b = .middle ∧ c = a ∧ c ≠ .middle) ∨
  (c = .middle ∧ a = b ∧ a ≠ .middle)

theorem values (a : Place) : charge a = -1 ∨ charge a = 1 ∨ charge a = 2 := by
  cases a <;> simp [charge]

theorem unique_charge : charge a₀ = charge a₁ ↔ a₀ = a₁ := by
  cases a₀ <;> cases a₁ <;> simp [charge]

theorem two : charge a₀ = 2 ↔ a₀ = .middle :=
  unique_charge (a₀ := a₀) (a₁ := .middle)

theorem exactly (a b c : Place) :
    4 ∣ charge a + charge b + charge c ↔ condition a b c := by
  have h := values a
  have k := values b
  have t := values c
  unfold condition Ne
  rw [← unique_charge (a₀ := b) (a₁ := c),← unique_charge (a₀ := c) (a₁ := a),
    ← unique_charge (a₀ := a) (a₁ := b),← two,← two,← two]
  omega

theorem reverse (a b : Place) :
    4 ∣ charge a + charge b ↔ b = OriginWalk.opposite a := by
  have h := values b
  rw [← unique_charge]
  cases a <;> simp only [charge,OriginWalk.opposite] at * <;> omega

theorem across (P : Positions G) :
    Gauge.skew G 4 (edge P) ↔ OriginWalk.paired P := by
  constructor
  · intro k x y e
    have h := k x y e
    rw [OriginTurn.edge_eq _ e,OriginTurn.edge_eq _ (G.symm e),reverse] at h
    exact h
  intro k x y e
  rw [OriginTurn.edge_eq _ e,OriginTurn.edge_eq _ (G.symm e),reverse]
  exact k _ _ e

theorem three (P : Positions G) (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) :
    4 ∣ edge P x y + edge P y z + edge P z x ↔
      condition (P x y a) (P y z b) (P z x c) := by
  rw [OriginTurn.edge_eq _ a,OriginTurn.edge_eq _ b,OriginTurn.edge_eq _ c,exactly]

theorem enforced (h : OriginWalk.returns P)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) :
    condition (P x y a) (P y z b) (P z x c) :=
  (three P a b c).mp (OriginTurn.triangle (OriginTurn.zero_iff.mpr h) a b c)

theorem pinned (a : G.edge x y) (b : G.edge y z) (c : G.edge z x)
    (q : P x y a = .plus) (r : P y z b = .plus) (h : OriginWalk.returns P) :
    P z x c = .middle := by
  have t := enforced h a b c
  simp [condition,q,r] at t
  exact t

end Xinghan.Joint.LocalPosition
