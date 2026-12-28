import FourteenFiveMomentBound

/-! 把五点平方展开式在同一组初始实现上求和。五条旧边的贡献全部固定。 -/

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


theorem linear (s : List V) (E : List (Edge V)) (F H : (V → Bool) → Int) :
    weighted s E (fun p => F p + H p) = weighted s E F + weighted s E H := by
  simp only [weighted,acc,Int.add_mul,sum_add]

theorem scale (s : List V) (E : List (Edge V)) (k : Int) (F : (V → Bool) → Int) :
    weighted s E (fun p => k * F p) = k * weighted s E F := by
  simp only [weighted,Int.mul_assoc,SignedSum.factor]

theorem five_terms (s : List V) (E : List (Edge V)) (F : Seat → (V → Bool) → Int) :
    weighted s E (fun p => five (fun i => F i p)) = five (fun i => weighted s E (F i)) := by
  simp only [five,linear]

theorem edge_terms (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    3 * weighted (s.erase v) E (rim Y) = -5 * Z (s.erase v) E := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  have f (i : Seat) := PairReading.edge a (FiveProbes.network w) (FiveProbes.active w)
    j (w.wheel.edge i)
  simp only [Probes.exact a.1 (PairReading.char _ _)] at f
  have a₁ := f .p
  have a₂ := f .q
  have a₃ := f .r
  have a₄ := f .s
  have a₅ := f .t
  unfold rim
  simp only [five,linear]
  omega

theorem diagonal_terms (nd : l.Nodup) (E : List (Edge V)) (Y : Seat → V) :
    weighted l E (star Y) = five (correlation l E Y) := by
  unfold star
  simp only [five,correlation,linear,Probes.exact nd (PairReading.char _ _)]

noncomputable def second (s : List V) (E : List (Edge V)) (Y : Seat → V) :=
  weighted s E (fun p => level Y p * level Y p)

theorem polar_sum (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    3 * second (s.erase v) E Y =
      3 * Z (s.erase v) E + 2 * margin (s.erase v) E Y := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  have f := edge_terms w j
  have k : weighted (s.erase v) E (fun _ => 5) = 5 * Z (s.erase v) E := by
    rw [weighted,group,SignedSum.factor]
  simp only [second,polar,linear,scale,k,diagonal_terms a.1,margin]
  omega

end Xinghan.Joint.FiveMoment
