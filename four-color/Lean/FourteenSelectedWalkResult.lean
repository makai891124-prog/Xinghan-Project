import FourteenLocalPositionResult

/-! 任取同源的抵达路线，每条边仅检验一次所得的闭路。 -/

namespace Xinghan.Joint.SelectedWalk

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

variable {m n : Int} {w₀ : V → Int}
theorem append (a : Sum P x y m) (b : Sum P y z n) : Sum P x z (m+n) := by
  induction b with
  | stay => rwa [Int.add_zero]
  | step _ h ih => rw [← Int.add_assoc]; exact ih.step h

theorem revert_sum (k : OriginWalk.paired P) (a : Sum P x y m) :
    ∃ n, Sum P y x n ∧ 4 ∣ m+n := by
  induction a with
  | stay => exact ⟨0,.stay _,by omega⟩
  | @step y z m _ h ih =>
    obtain ⟨n,b,t⟩ := ih
    have q := (LocalPosition.across P).mpr k y z h
    rw [OriginTurn.edge_eq P h] at q
    exact ⟨_,append (OriginTurn.step P (G.symm h)) b,by omega⟩

def arrival (P : Positions G) (w : V → Int) :=
  ∀ x, Sum P (start P x) x (w x)

theorem select (P : Positions G) : ∃ w₀, arrival P w₀ := by
  have q : ∀ x, ∃ t, Sum P (start P x) x t := by
    intro x
    obtain ⟨t,k,_⟩ := OriginTurn.add_up (OriginWalk.reads P x)
    exact ⟨t,k⟩
  exact ⟨fun x => Classical.choose (q x),fun x => Classical.choose_spec (q x)⟩

theorem check_at (a : arrival P w₀) (k : OriginWalk.paired P) (e : G.edge x y) :
    ∃ n, Sum P y (start P y) n ∧ 4 ∣ w₀ y + n ∧
      Sum P (start P x) (start P x) (w₀ x + edge P x y + n) := by
  obtain ⟨n,t,u⟩ := revert_sum k (a y)
  refine ⟨n,t,u,?_⟩
  have z := append (OriginTurn.extend (a x) e) t
  rw [← OriginWalk.same_start P e] at z
  exact z

theorem one_per_edge (a : arrival P w₀) : flat P ↔
    ∀ x y, G.edge x y → 4 ∣ w₀ x + edge P x y - w₀ y := by
  constructor
  · intro k x y e
    obtain ⟨_,_,h,t⟩ := check_at a (OriginWalk.back_step (OriginTurn.zero_iff.mp k)) e
    have u := k _ _ t
    omega
  intro h
  apply OriginTurn.from_primitive
  refine ⟨w₀,fun x y e => ?_⟩
  have q := h x y e
  omega

end Xinghan.Joint.SelectedWalk
