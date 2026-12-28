import FourteenOriginWalkResult

/-! 给三种原点位置记整数。换一条边时，四象限编号的差恰是这个整数模四的余数。 -/

namespace Xinghan.Joint.OriginTurn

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

def tag : Color → Int
  | (true,true) => 0
  | (false,true) => 1
  | (false,false) => 2
  | (true,false) => 3

def charge : Place → Int
  | .minus => -1
  | .middle => 2
  | .plus => 1

theorem bounds (a : Color) : 0 ≤ tag a ∧ tag a < 4 := by
  obtain ⟨a,b⟩ := a
  cases a <;> cases b <;> decide

theorem inject (e : tag α = tag β) : α = β := by
  obtain ⟨a,b⟩ := α
  obtain ⟨k,t⟩ := β
  cases a <;> cases b <;> cases k <;> cases t <;> simp_all [tag]

theorem angle (j : Place) (a : Color) : tag (mate j a) = (tag a + charge j) % 4 := by
  obtain ⟨a,b⟩ := a
  cases j <;> cases a <;> cases b <;> decide

inductive Sum (P : Positions G) : V → V → Int → Prop
  | stay (x : V) : Sum P x x 0
  | step {x y z : V} {m : Int} (t : Sum P x y m) (e : G.edge y z) :
      Sum P x z (m + charge (P y z e))

def flat (P : Positions G) := ∀ x m, Sum P x x m → m % 4 = 0

theorem lift (e : Sum P x y k) (a : Color) :
    ∃ b, Trace P x a y b ∧ tag b = (tag a + k) % 4 := by
  induction e with
  | stay =>
    have u := bounds a
    exact ⟨_,.stay _ _,by omega⟩
  | step _ h ih =>
    obtain ⟨b,v,r⟩ := ih
    refine ⟨_,v.step h,?_⟩
    rw [angle,r]
    omega

theorem add_up (e : Trace P x α y β) :
    ∃ m, Sum P x y m ∧ tag β = (tag α + m) % 4 := by
  induction e with
  | stay a =>
    have z := bounds a
    exact ⟨_,.stay _,by omega⟩
  | step _ h ih =>
    obtain ⟨m,v,r⟩ := ih
    refine ⟨_,v.step h,?_⟩
    rw [angle,r]
    omega

theorem zero_iff : flat P ↔ returns P := by
  constructor
  · intro h x a b e
    obtain ⟨m,t,r⟩ := add_up e
    have z := h _ _ t
    have k := bounds a
    apply inject
    omega
  intro a x m t
  obtain ⟨b,e,r⟩ := lift t (true,true)
  rw [← a _ _ _ e] at r
  simp [tag] at r
  omega

theorem iff_flat : Colorable G.edge ↔ ∃ P : Positions G, flat P := by
  simp only [zero_iff,OriginWalk.iff_returns]

theorem four_iff : FourColor ↔
    ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s →
      ∃ P : Positions G, flat P := by
  simp only [zero_iff,OriginWalk.four_iff]

end Xinghan.Joint.OriginTurn
