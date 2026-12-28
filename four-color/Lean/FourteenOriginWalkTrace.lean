import FourteenOriginAtlasResult

/-! 时间是沿图边行走的逐次记录。每次只选原点所处的三个位置之一，携带四种符号的相对转向。 -/

namespace Xinghan.Joint.OriginWalk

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

abbrev Positions (G : Graph V) := ∀ x y, G.edge x y → Place

inductive Trace (P : Positions G) : V → Color → V → Color → Prop
  | stay (x : V) (a : Color) : Trace P x a x a
  | step {x y z : V} {a b : Color} (t : Trace P x a y b) (e : G.edge y z) :
      Trace P x a z (mate (P y z e) b)

def returns (P : Positions G) :=
  ∀ x a b, Trace P x a x b → a = b

def independent (P : Positions G) :=
  ∀ x y a b c, Trace P x a y b → Trace P x a y c → b = c

def opposite : Place → Place
  | .minus => .plus
  | .middle => .middle
  | .plus => .minus

def paired (P : Positions G) :=
  ∀ x y (e : G.edge x y), P y x (G.symm e) = opposite (P x y e)

variable {P : Positions G}

theorem single (P : Positions G) (h : G.edge x y) (a : Color) :
    Trace P x a y (mate (P x y h) a) := (Trace.stay x a).step h

theorem concat (e : Trace P x α y β) (t : Trace P y β z γ) : Trace P x α z γ := by
  induction t with
  | stay => exact e
  | step _ h ih => exact (ih e).step h

theorem invert (j : Place) (a : Color) : mate (opposite j) (mate j a) = a := by
  cases j <;> simp [opposite,mate,cw,ccw,across]

theorem unique_turn {j' : Place} (t : mate j α = mate j' α) : j = j' := by
  rw [← MovingOrigin.positions α j,t,MovingOrigin.positions]

theorem back_step (a : returns P) : paired P := by
  intro x y e
  let t : Color := (false,false)
  have h := a _ _ _ ((single P e t).step (G.symm e))
  have u := h.symm.trans (invert (P x y e) t).symm
  have v := congrArg (MovingOrigin.place (mate (P x y e) t)) u
  rwa [MovingOrigin.positions,MovingOrigin.positions] at v

theorem backwards (h : paired P) (u : Trace P x α y β) : Trace P y β x α := by
  induction u with
  | stay => exact .stay _ _
  | @step v w a b _ e ih =>
    have k := single P (G.symm e) (mate (P v w e) b)
    rw [h _ _ e,invert] at k
    exact concat k ih

theorem unique (a : returns P) : independent P := by
  intro x y u v w t j
  exact a _ _ _ (concat (backwards (back_step a) t) j)

theorem iff_independent : returns P ↔ independent P :=
  ⟨unique,fun k _ _ _ e => k _ _ _ _ _ (.stay _ _) e⟩

end Xinghan.Joint.OriginWalk
