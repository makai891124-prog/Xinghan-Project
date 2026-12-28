import FourteenEdgeScoreValue

/-! 给共阶而异位的两点添一个边数，能把整平方和控制到任意要求的正阶。 -/

namespace Xinghan.Joint.EdgeScore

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
open Xinghan.Joint.Orders (odd reduced unit reading)
open Xinghan.Joint.FiveScalar (unpack)

theorem congruent (x : α % 5 = ι % 5) (y : β % 5 = κ % 5)
    (z : γ % 5 = δ % 5) :
    energy α β γ % 5 = energy ι κ δ % 5 := by
  have u (a b c d : Int) (e : a % 5 = c % 5) (f : b % 5 = d % 5) :
      a*b % 5 = c*d % 5 := by rw [Int.mul_emod,e,f,← Int.mul_emod]
  have r := u _ _ _ _ (show (α-β)%5=(ι-κ)%5 by omega) (show (α-β)%5=(ι-κ)%5 by omega)
  have t := u _ _ _ _ (show (2*(α+β))%5=(2*(ι+κ))%5 by omega)
    (show (α+β)%5=(ι+κ)%5 by omega)
  have b := u _ _ _ _ z z
  unfold energy
  omega

theorem first (a : ¬5 ∣ α) (b : ¬5 ∣ β) (e : α % 5 ≠ β % 5) :
    ∃ w : Int, ¬5 ∣ w ∧ 5 ∣ energy α β w := by
  have k : unpack α ≠ unpack β := by
    intro u
    apply e
    rw [← FiveScalar.one_inverse a,← FiveScalar.one_inverse b,u]
  obtain ⟨w,h,r⟩ := ten_edge k
  have z := congruent (γ:=w) (FiveScalar.one_inverse a) (FiveScalar.one_inverse b) rfl
  rw [h] at z
  exact ⟨w,r,by omega⟩

end Xinghan.Joint.EdgeScore
