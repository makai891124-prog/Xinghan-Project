import RimProbeSeatTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

def seatTurn (i j : Fin 5) : ℤ := (2*((j.val : ℤ)-i.val)+2)%5-2

lemma seatTurn.skew (i j : Fin 5) : seatTurn i j = - seatTurn j i := by
  unfold seatTurn
  omega

lemma seatTurn.unit (i j : Fin 5) : seatTurn i j = 2 ↔ j = i+1 := by
  revert i j
  decide

lemma faceMarks.small (f : faceMarks M a b c)
    (u : markedAt M a i) (v : markedAt M b j) (w : markedAt M c k) :
    seatTurn i j < 2 ∨ seatTurn j k < 2 := by
  by_contra! e
  have s : seatTurn i j = 2 := by unfold seatTurn at *; omega
  have t : seatTurn j k = 2 := by unfold seatTurn at *; omega
  rw [seatTurn.unit] at s t
  have h : i = j-1 := (eq_sub_iff_add_eq.mpr s.symm)
  rw [h] at u
  rw [t] at w
  exact f.no_run u v w

lemma faceMarks.nonpos (f : faceMarks M a b c)
    (u : markedAt M a i) (v : markedAt M b j) (w : markedAt M c k) :
    seatTurn i j + seatTurn j k + seatTurn k i ≤ 0 := by
  have e := f.small u v w
  have m := f.roll.small v w u
  have n := f.roll.roll.small w u v
  unfold seatTurn at *
  omega

theorem faceMarks.turn (f : faceMarks M a b c)
    (u : markedAt M a i) (v : markedAt M b j) (w : markedAt M c k) :
    seatTurn i j + seatTurn j k + seatTurn k i = 0 := by
  have s := f.nonpos u v w
  have t := f.flip.nonpos w v u
  rw [seatTurn.skew k j,seatTurn.skew j i,seatTurn.skew i k] at t
  omega
end Frontier

end Xinghan.Plane
