import FourteenFiveProbesDisk

/-! 每个对角位置只计一次。任意合法环读数有一或两处相等。若已知中心色，还能排除一。 -/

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


def five (f : Seat → Int) := f .p + f .q + f .r + f .s + f .t

theorem rotate (f : Seat → Int) (o : Seat) : five (fun i => f (atSeat o i)) = five f := by
  cases o <;> simp [five,atSeat,next] <;> omega

noncomputable def hits (Y : Seat → V) (g : V → Color) (o : Seat) :=
  mark (g (Y o) = g (Y (next (next o))))

theorem change_view (Y : Seat → V) (g : V → Color) (o : Seat) :
    five (hits (pos Y o) g) = five (hits Y g) := by
  rw [← rotate (hits Y g) o]
  apply congrArg five
  funext i
  simp only [hits,pos,Shadow.next_at]

theorem head_hit (h : Merge (g₁ ∘ Y) o) : hits (pos Y o) g₁ .p = 1 := by
  have e : g₁ (pos Y o .p) = g₁ (pos Y o (next (next .p))) := h
  simp [hits,mark,e]

theorem at_least (w : Wheel G v Y) (k : Good G v g₁) : 1 ≤ five (hits Y g₁) := by
  obtain ⟨o,e⟩ := Fixed.has_merge w k
  rw [← change_view Y g₁ o]
  have r (i) : 0 ≤ hits (pos Y o) g₁ i := marked _
  unfold five
  rw [head_hit e]
  have := r .q
  have := r .r
  have := r .s
  have := r .t
  omega

theorem unshared (w : Wheel G v Y) (k : Good G v g₁) (i : Seat) :
    hits Y g₁ i + hits Y g₁ (next (next i)) ≤ 1 := by
  have n := k _ _ (w.edge (next (next (next (next i)))))
  rw [Shadow.cycle] at n
  unfold hits mark
  split <;> split <;> grind

theorem at_most (w : Wheel G v Y) (k : Good G v g₁) : five (hits Y g₁) ≤ 2 := by
  have a := unshared w k .p
  have b := unshared w k .q
  have c := unshared w k .r
  have d := unshared w k .s
  have e := unshared w k .t
  simp only [next,five] at *
  omega

theorem one (w : Wheel G v Y) (k : Good G v g₁) (b : ¬ DoubleUse G v) :
    five (hits Y g₁) = 1 := by
  obtain ⟨o,e⟩ := Fixed.has_merge w k
  have h := Fixed.chart_at w b k e
  have r (i) : hits Y g₁ i = mark (i = o) := by
    change mark (Merge (g₁ ∘ Y) i) = _
    rw [h.unique]
  unfold five
  simp only [r]
  cases o <;> simp [mark]

end Xinghan.Joint.FiveProbes
