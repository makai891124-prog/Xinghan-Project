import FourteenFiveMomentSpin

/-! 恒号会把奇环交给一位交替，因而只能出现绝对值一或三。无需列举任何边界配色。 -/

namespace Xinghan.Joint.FiveMoment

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}

open Chambers (tri)
open Xinghan.Shadow (next atSeat Merge)
open Xinghan.Fixed (Wheel Good pos)
open PairReading (sample together)
variable {o : Seat} {g₁ : V → Color}

open FiveProbes (five margin correlation)
open PairReading (read)


theorem spin_inj {a b : Bool} (e : spin a = spin b) : a = b := by
  cases a <;> cases b <;> simp_all [spin]

theorem obstruction (w : Wheel G v Y) (g : Good G v (label p q))
    (h : ∀ i, p (Y i) = p (Y .p)) : False := by
  have f (i) : q (Y i) ≠ q (Y (next i)) := by
    intro e
    exact g _ _ (w.edge i) (Prod.ext ((h i).trans (h _).symm) e)
  have pair (i) := Gauge.bit_unique (Ne.symm (f i)) (f (next i))
  exact f .t ((pair .r).symm.trans (pair .p).symm)

theorem bound (w : Wheel G v Y) (g : Good G v (label p q)) :
    -3 ≤ level Y p ∧ level Y p ≤ 3 := by
  have r := odd Y p
  apply Classical.byContradiction
  intro n
  have k (i : Seat) : -1 ≤ spin (p (Y i)) ∧ spin (p (Y i)) ≤ 1 := by
    unfold spin
    split <;> omega
  have a := k .p
  have b := k .q
  have c := k .r
  have d := k .s
  have e := k .t
  apply obstruction w g
  intro i
  apply spin_inj
  simp only [level,five] at n r
  cases i <;> omega

noncomputable def minority (Y : Seat → V) (p : V → Bool) :=
  mark (level Y p = 3 ∨ level Y p = -3)

theorem square (w : Wheel G v Y) (g : Good G v (label p q)) :
    level Y p * level Y p = 1 + 8 * minority Y p := by
  have h := bound w g
  have k := odd Y p
  have u : level Y p = -3 ∨ level Y p = -1 ∨ level Y p = 1 ∨ level Y p = 3 := by omega
  rcases u with u|u|u|u <;> simp [minority,mark,u]

end Xinghan.Joint.FiveMoment
