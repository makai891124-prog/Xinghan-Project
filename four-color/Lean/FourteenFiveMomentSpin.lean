import FourteenFiveProbesResult

/-! 对一份顶点读数，只看五个边界符号之和。它是奇数，其平方同时读出边和对角线。 -/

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


def spin (b : Bool) : Int := if b then -1 else 1

def level (Y : Seat → V) (p : V → Bool) := five fun i => spin (p (Y i))

def rim (Y : Seat → V) (p : V → Bool) :=
  five fun i => read (Y i) (Y (next i)) p

def star (Y : Seat → V) (p : V → Bool) :=
  five fun i => read (Y i) (Y (next (next i))) p

theorem product (x y : V) (p : V → Bool) : read x y p = spin (p x) * spin (p y) := by
  unfold PairReading.read spin
  cases p x <;> cases p y <;> rfl

theorem unit (b : Bool) : spin b * spin b = 1 := by cases b <;> rfl

theorem polar (Y : Seat → V) (p : V → Bool) :
    level Y p * level Y p = 5 + 2 * rim Y p + 2 * star Y p := by
  have a := unit (p (Y .p))
  have b := unit (p (Y .q))
  have c := unit (p (Y .r))
  have d := unit (p (Y .s))
  have e := unit (p (Y .t))
  simp only [level,five,rim,star,product,next]
  grind only

theorem odd (Y : Seat → V) (p : V → Bool) :
    level Y p % 2 = 1 ∧ -5 ≤ level Y p ∧ level Y p ≤ 5 := by
  have k (b : Bool) : spin b % 2 = 1 ∧ -1 ≤ spin b ∧ spin b ≤ 1 := by
    cases b <;> simp [spin]
  have a := k (p (Y .p))
  have b := k (p (Y .q))
  have c := k (p (Y .r))
  have d := k (p (Y .s))
  have e := k (p (Y .t))
  simp only [level,five]
  omega

theorem minimum (Y : Seat → V) (p : V → Bool) : 1 ≤ level Y p * level Y p := by
  have o := odd Y p
  by_cases u : 0 < level Y p
  · exact Int.mul_pos u u
  · have h : 0 < -level Y p := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using (show (1 : Int) ≤ -level Y p * -level Y p from Int.mul_pos h h)

end Xinghan.Joint.FiveMoment
