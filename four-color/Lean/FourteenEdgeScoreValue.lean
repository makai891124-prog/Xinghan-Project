import FourteenEdgeScoreLocal

/-! 对一条异色边临时添第三个名字，逐边得到规范值 20。 -/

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

theorem named {a b c : Color} (i : a ≠ b) (j : b ≠ c) (k : c ≠ a) :
    score (Moments.weigh a) (Moments.weigh b) (Moments.weigh c) = 10 := by
  let H : Graph Color :=
    ⟨fun x y => x ≠ y,fun e => Ne.symm e,fun _ e => e rfl⟩
  have p : Proper H.edge id := fun _ _ e => e
  exact Moments.ten p _ _ _ ⟨i,j,k⟩

noncomputable def code (x : Int) := unpack (unit (2*x))

theorem residue {a b : Color} (k : a ≠ b) : Moments.weigh a % 5 ≠ Moments.weigh b % 5 := by
  intro h
  have e : unpack (Moments.weigh a) = unpack (Moments.weigh b) := by
    unfold unpack
    rw [h]
  rw [FiveScalar.other_inverse,FiveScalar.other_inverse] at e
  exact k e

theorem ten_edge {a b : Color} (i : a ≠ b) :
    ∃ w : Int, energy (Moments.weigh a) (Moments.weigh b) w = 20 ∧ ¬5 ∣ w := by
  obtain ⟨c,j,k,_⟩ := Xinghan.Kempe.three_miss a b b
  let H : Graph Color :=
    ⟨fun x y => x ≠ y,fun e => Ne.symm e,fun _ e => e rfl⟩
  have p : Proper H.edge id := fun _ _ e => e
  have t : tri H a b c := ⟨i,k.symm,j⟩
  have v : Moments.weigh (missing a b c) =
      gapValue (Moments.weigh a) (Moments.weigh b) (Moments.weigh c) :=
    Moments.centered p t
  have q := residue (omits a b c).2.2
  unfold gapValue at v
  refine ⟨Moments.weigh a + Moments.weigh b + 2*Moments.weigh c,?_,by omega⟩
  rw [← square, named i k.symm j]
  rfl

theorem changes (h : odd (energy α β γ)) : α ≠ 0 ∧ β ≠ 0 ∧ code α ≠ code β := by
  have v : odd (score (2*α) (2*β) (γ-α-β)) := by rw [reverse]; exact twice h
  obtain ⟨_,_,i,j,_⟩ := Orders.common v
  refine ⟨?_,?_,(separate h).2.2⟩
  · rintro rfl
    simp [Orders.unit] at i
  rintro rfl
  simp [Orders.unit] at j

end Xinghan.Joint.EdgeScore
