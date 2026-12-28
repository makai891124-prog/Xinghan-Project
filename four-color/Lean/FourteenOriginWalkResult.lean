import FourteenOriginWalkSelect

/-! 可同时旋转整个连通簇。从任意初始符号出发的闭合，是同一条条件。 -/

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

variable {P : Positions G}

theorem commute (j k : Place) (a : Color) : mate j (mate k a) = mate k (mate j a) := by
  cases j <;> cases k <;> simp [mate,cw,across,ccw]

theorem turn (h : carries P f) (j : Place) : carries P (fun x => mate j (f x)) := by
  intro x y e
  rw [commute,h x y e]

theorem follow (k : carries P f) (u : Trace P x α y β) (a : α = f x) : β = f y := by
  induction u with
  | stay => exact a
  | step _ e ih => rw [ih a,k _ _ e]

theorem all_starts (k : carries P f) : returns P := by
  intro x a b t
  by_cases e : f x = a
  · exact e.symm.trans (follow k t e.symm).symm
  have s := (MovingOrigin.realize e).symm
  exact s.trans (follow (turn k (MovingOrigin.place (f x) a)) t s).symm

def extract (G : Graph V) (f : V → Color) : Positions G :=
  fun x y _ => MovingOrigin.place (f x) (f y)

theorem produced (h : Proper G.edge f) : carries (extract G f) f :=
  fun _ _ e => MovingOrigin.realize (h _ _ e)

theorem recover (k : carries P f) : extract G f = P := by
  funext x y e
  change MovingOrigin.place (f x) (f y) = P x y e
  rw [← k x y e,MovingOrigin.positions]

theorem same_positions (a : returns P) : extract G (color P) = P := recover (consistent a)

theorem iff_returns : Colorable G.edge ↔ ∃ P : Positions G, returns P := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,all_starts (produced h)⟩
  rintro ⟨_,k⟩
  exact ⟨_,restore k⟩

theorem four_iff : FourColor ↔
    ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s →
      ∃ P : Positions G, returns P :=
  ⟨fun h V G s p n => iff_returns.mp (h V G s p n),
    fun h V G s p n => iff_returns.mpr (h V G s p n)⟩

end Xinghan.Joint.OriginWalk
