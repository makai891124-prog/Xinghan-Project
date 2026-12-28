import FourteenMomentsResult

/-! 模五所需的算术用整数恒等式和归纳完成。无需试取各个余数。 -/

namespace Xinghan.Joint.FiveScalar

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}
open Xinghan.Joint.Moments (score equal_score gapValue extend)

theorem fifth_nat (n : Nat) : (5 : Int) ∣ (n : Int)^5 - n := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t + (n:Int)^4 + 2*n^3 + 2*n^2 + n,?_⟩
    rw [Int.natCast_succ]
    grind only

theorem fifth (α : Int) : 5 ∣ α^5 - α := by
  obtain ⟨t,h⟩ := fifth_nat α.natAbs
  by_cases i : 0 ≤ α
  · rw [show (α.natAbs : Int) = α by omega] at h
    exact ⟨t,h⟩
  rw [show (α.natAbs : Int) = -α by omega] at h
  exact ⟨-t,by grind only⟩

theorem square_zero (h : 5 ∣ α * α) : 5 ∣ α := by
  obtain ⟨b,u⟩ := fifth α
  obtain ⟨t,v⟩ := h
  refine ⟨t * α^3 - b,?_⟩
  grind only

theorem anisotropic (h : 5 ∣ α * α - 2 * β * β) : 5 ∣ α ∧ 5 ∣ β := by
  obtain ⟨t,w⟩ := h
  obtain ⟨a,p⟩ := fifth α
  obtain ⟨b,q⟩ := fifth β
  have six : α^6 - 8*β^6 = 5*(t*(α^4+2*α^2*β^2+4*β^4)) := by
    rw [← Int.mul_assoc,← w]
    grind only
  have f : 6*(β*β) = 5*(t + a*α - 8*b*β - t*(α^4+2*α^2*β^2+4*β^4)) := by
    grind only
  have u : 5 ∣ β * β := by omega
  rw [Int.mul_assoc 2 β β] at w
  exact ⟨square_zero (α:=α) (by omega),square_zero u⟩

end Xinghan.Joint.FiveScalar
