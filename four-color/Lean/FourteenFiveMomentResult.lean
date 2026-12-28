import FourteenFiveMomentAverage

/-! 最后只看一个二值场。四比一的各簇从同一张图上的核取权，三比二的全部消去。 -/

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


noncomputable def imbalance (s : List V) (E : List (Edge V)) (Y : Seat → V) :=
  weighted s E (minority Y)

theorem sum (w : Wheel G v Y) (a : Supports (cut G v) l) (j : presents (cut G v) E) :
    second l E Y = Z l E + 8 * imbalance l E Y := by
  have h : second l E Y = weighted l E (fun p => 1 + 8 * minority Y p) := by
    apply SignedSum.change
    intro p _
    have b := AdjacencySum.contains a j
    by_cases k : 0 < slice E p
    · obtain ⟨q,r⟩ := (SignedSum.extend b a.1 p).mp k
      exact congrArg (· * slice E p) (square w ((AdjacencySum.proper_iff j).mp r))
    · have n := nonnegative b a.1 p
      simp [show slice E p = 0 by omega]
  rw [h,linear,scale]
  have k : weighted l E (fun _ => 1) = Z l E := by rw [group]; simp [weighted]
  rw [k]
  rfl

theorem twelve (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    margin (s.erase v) E Y = 12 * imbalance (s.erase v) E Y := by
  have h := polar_sum w j
  rw [sum w.wheel (cut_support w.supp) j] at h
  omega

theorem four_to_one (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    DoubleUse G v ↔ ∃ p ∈ switchCube (s.erase v),
      (level Y p = 3 ∨ level Y p = -3) ∧ ¬Cancellation.bad E p := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  have b := AdjacencySum.contains a j
  have h (p : V → Bool) : 0 ≤ minority Y p * slice E p :=
    Int.mul_nonneg (marked _) (nonnegative b a.1 p)
  have r (p : V → Bool) : 0 < minority Y p * slice E p ↔
      (level Y p = 3 ∨ level Y p = -3) ∧ ¬Cancellation.bad E p := by
    rw [← Cancellation.criterion b a.1 p,← SignedSum.extend b a.1 p]
    by_cases k : level Y p = 3 ∨ level Y p = -3 <;> simp only [minority,mark,k] <;> simp
  rw [FiveProbes.iff_margin w j,twelve w j]
  have e : 0 < imbalance (s.erase v) E Y ↔ ∃ p ∈ switchCube (s.erase v),
      (level Y p = 3 ∨ level Y p = -3) ∧ ¬Cancellation.bad E p := by
    unfold imbalance weighted
    rw [SignedSum.positive (fun p _ => h p)]
    simp only [r]
  rw [← e]
  omega

theorem second_criterion (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    DoubleUse G v ↔ Z (s.erase v) E < second (s.erase v) E Y := by
  rw [FiveProbes.iff_margin w j]
  have := polar_sum w j
  omega

end Xinghan.Joint.FiveMoment
