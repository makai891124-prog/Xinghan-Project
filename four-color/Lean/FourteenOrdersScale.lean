import FourteenOrdersCommon

/-! 不给邻边预设任何比较，读出同阶及四种可能的首个非零数字。 -/

namespace Xinghan.Joint.Orders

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
open Xinghan.Joint.FiveScalar (dark swap roll collision unpack)
variable {n q r : Nat}

def opens (G : Graph V) (u : V → Int) :=
  ∀ x y z, tri G x y z → odd (score (u x) (u y) (u z))

def covered (G : Graph V) :=
  ∀ x y, G.edge x y → ∃ z, tri G x y z

theorem distinct (h : odd (score α β γ)) :
    reading α = reading β ∧ unit α % 5 ≠ unit β % 5 ∧ unpack (unit α) ≠ unpack (unit β) := by
  obtain ⟨i,_,a,b,_,t⟩ := common h
  have u : unit α % 5 ≠ unit β % 5 := fun e => a (collision t e)
  refine ⟨i,u,fun k => u ?_⟩
  rw [← FiveScalar.one_inverse a,← FiveScalar.one_inverse b,k]

theorem edge (p : covered G) (h : opens G u₁) (e : G.edge x y) :
    reading (u₁ x) = reading (u₁ y) ∧
    unit (u₁ x) % 5 ≠ unit (u₁ y) % 5 ∧ unpack (unit (u₁ x)) ≠ unpack (unit (u₁ y)) := by
  obtain ⟨z,t⟩ := p _ _ e
  exact distinct (h _ _ _ t)

theorem restore (p : covered G) (h : opens G u₁) :
    Proper G.edge (unpack ∘ unit ∘ u₁) :=
  fun _ _ e => (edge p h e).2.2

theorem synchronized (h : opens G u₁) (u : Walk G.edge (fun _ => True) x y) (p : covered G) :
    reading (u₁ x) = reading (u₁ y) := by
  induction u with
  | start => rfl
  | step _ e _ ih => exact ih.trans (edge p h (e.elim id (fun a => G.symm a))).1

theorem double_pow (n : Nat) :
    (5 : Int)^n * 5^n = 25^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    grind only

theorem scale_ten (h : δ ≠ 0) : odd (10*δ*δ) := by
  obtain ⟨n,a,i,r⟩ := split h
  refine ⟨n,2*(a*a),?_,fun k => r (FiveScalar.square_zero (by omega))⟩
  rw [i,← double_pow]
  grind only

end Xinghan.Joint.Orders
