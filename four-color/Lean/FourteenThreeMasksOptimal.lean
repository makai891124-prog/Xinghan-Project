import FourteenThreeMasksSplit

/-! 同一份染色在所有改名下同时达到各自首位允许的最小数。 -/

namespace Xinghan.Joint.ThreeMasks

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList current)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.Detach (unbroken size)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.Prescribe (realized fits)
open Xinghan.Joint.Orbit (records)
variable {g g₁ g₂ : V → Color} {r : Color → Color}
  {μ ν : V → Bool} {T M N : V → V → Int} {A : V → V → Prop}

def optimal (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (g : V → Color) :=
  let T := current fs g
  let μ := first g
  routes fs Y D T ∧ fits D T μ ∧ LeastMark.least Y fs D μ T ∧
    LeastMark.half fs D μ T ∧ unbroken fs D T

theorem own (m : sheet G v Y fs) (d : insideList Y fs D) (g : V → Color) :
    records fs D (current fs g) g :=
  fun _ _ i => (Prescribe.live_mod m d i g).symm

theorem minimal (m : sheet G v Y fs) (d : insideList Y fs D)
    (u : least (cut G v) fs D g) :
    optimal Y fs D g := by
  obtain ⟨t,f,h⟩ := Prescribe.required m d
    (show realized (cut G v) fs D (current fs g) (first g) from ⟨g,u.1,rfl,own m d g⟩)
  have j : LeastMark.least Y fs D (first g) (current fs g) := by
    intro M k b
    obtain ⟨g₁,c,e,r⟩ := (Prescribe.exact m d).mpr ⟨t,b,k⟩
    have z := u.2 _ c
    rw [split m d u.1 (own m d g),split m d c r,e] at z
    omega
  exact ⟨h,f,j,(LeastMark.exact m d h f).mpr j,LeastMark.unbroken_of m d h f j⟩

theorem all (m : sheet G v Y fs) (d : insideList Y fs D)
    (u : least (cut G v) fs D g) (i : Function.Injective r) :
    optimal Y fs D (r ∘ g) :=
  minimal m d (rename u i)

theorem simultaneous (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) :
    ∃ g₁, least (cut G v) fs D g₁ ∧ ∀ r : Color → Color, Function.Injective r →
      optimal Y fs D (r ∘ g₁) := by
  obtain ⟨g₁,u⟩ := exists_least a fs D
  exact ⟨g₁,u,fun _ i => all m d u i⟩

end Xinghan.Joint.ThreeMasks
