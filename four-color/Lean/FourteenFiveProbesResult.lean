import FourteenFiveProbesExits

/-! 五个核筛量与总量只用同一张删点图。带符号的线性组合直接计数能放回中心的全部实现。 -/

namespace Xinghan.Joint.FiveProbes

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


noncomputable def correlation (l : List V) (E : List (Edge V)) (Y : Seat → V) (i : Seat) :=
  coefficient l E (PairReading.read (Y i) (Y (next (next i))))

noncomputable def margin (l : List V) (E : List (Edge V)) (Y : Seat → V) :=
  Z l E + 3 * five (correlation l E Y)

theorem add_back (l : List V) (E : List (Edge V)) (Y : Seat → V) :
    exits l E Y + number l E =
      five (fun i => PairReading.together l E (Y i) (Y (next (next i)))) := by
  change sample l E (fun p q => five (hits Y (label p q)) - 1) + _ = _
  rw [← PairReading.total,← PairReading.plus]
  simp only [Int.sub_add_cancel,five,hits,PairReading.plus,PairReading.together]

theorem normalize (a : Supports H l) (m : net H) (u : tight H l) (j : presents H E)
    (Y : Seat → V) :
    4 ^ l.length * margin l E Y = 2 ^ (E.length + 1) * (4 * exits l E Y) := by
  have e (i : Seat) := PairReading.together_count a m u j (Y i) (Y (next (next i)))
  have h := TriangleMass.exact_count a m u j
  have b := add_back l E Y
  have p := e .p
  have q := e .q
  have r := e .r
  have t := e .t
  have d := e .s
  unfold margin correlation
  unfold five at b ⊢
  have extra := congrArg (fun n => (2 : Int) ^ (E.length+1) * n) b
  simp only [Int.mul_add,Int.mul_left_comm (_ ^ _) 3,Int.mul_left_comm (_ ^ _) 4] at p q r t d extra ⊢
  omega

theorem iff_margin (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    DoubleUse G v ↔ 0 < margin (s.erase v) E Y := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  rw [← positive_iff w.wheel j a]
  have h := normalize a (network w) (active w) j Y
  rw [← Int.mul_assoc] at h
  exact scale_pos h (Int.pow_pos (by decide)) (Int.mul_pos (Int.pow_pos (by decide)) (by decide))

noncomputable def diskEdges (G : Graph V) (s : List V) (v : V) :=
  AdjacencySum.edges (cut G v) (s.erase v)

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    0 < margin (s.erase v) (diskEdges G s v) Y

theorem four_iff_margin : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs w
    exact (iff_margin w (AdjacencySum.present (cut_support w.supp))).mp (h V G s v Y fs w)
  · intro h V G s v Y fs w
    exact (iff_margin w (AdjacencySum.present (cut_support w.supp))).mpr (h V G s v Y fs w)

end Xinghan.Joint.FiveProbes
