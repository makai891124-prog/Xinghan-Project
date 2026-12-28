import FourteenHalfTurnWindow

/-! 任意非零整数方向。把每个阈值移开半格，不必约定轴上点的符号。 -/

namespace Xinghan.Joint.GridWindow

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (pull along norm scale)
open JointHit (single hits leaves pins separates)
open RotatingField (half sheet)
variable {b p q : Point} {S T : Point → Prop} {m n : Int}

abbrev Camera := RotatingField.Frame Point Int

def opposite (b : Point) : Point := (-b.1,-b.2)

theorem reflected (b p : Point) :
    pull (opposite b) p = (-(pull b p).1,-(pull b p).2) := by
  apply Prod.ext <;> simp only [opposite,pull] <;> grind only

theorem flip (b : Point) : HalfTurn.order_flip pull b (opposite b) := by
  intro p q
  rw [reflected,reflected]
  exact ⟨Int.neg_le_neg_iff.symm,Int.neg_le_neg_iff.symm⟩

theorem back (b p : Point) : along b (pull b p) = scale (norm b) p := by
  apply Prod.ext <;> simp only [along,pull,scale,norm] <;> grind only

theorem faith (h : b ≠ (0,0)) : ∀ p q, pull b p = pull b q → p = q := by
  intro p q e
  have u := congrArg (along b) e
  rw [back,back] at u
  have t := OriginPlane.positive h
  have d : norm b ≠ 0 := by omega
  exact Prod.ext (Int.eq_of_mul_eq_mul_left d (congrArg Prod.fst u))
    (Int.eq_of_mul_eq_mul_left d (congrArg Prod.snd u))

def bound (a : Bool) (x : Int) := if a then 2*x-1 else 2*x+1

def place (α : Color) (b p : Point) : Camera :=
  (b,bound α.1 (pull b p).1,bound α.2 (pull b p).2)

def axes (b p : Point) := scale 2 (pull b p)

def reads (α : Color) := sheet axes α

def clear (c : Camera) := ∀ q, (axes c.1 q).1 ≠ c.2.1 ∧ (axes c.1 q).2 ≠ c.2.2

theorem safe (α : Color) (b p : Point) : clear (place α b p) := by
  intro q
  simp only [axes,scale,place,bound]
  split <;> split <;> omega

theorem between (a : Bool) (x y : Int) :
    half a (bound a x) (2*y) ↔ half a x y := by
  cases a <;> simp [half,bound] <;> omega

theorem view (α : Color) (b p q : Point) :
    reads α (place α b p) q ↔ sheet pull α (HalfTurn.view pull b p) q := by
  exact and_congr (between _ _ _) (between _ _ _)

theorem narrow (t : b ≠ (0,0)) (p : Point) (α : Color) :
    pins (reads α) p (place α b p) (place α (opposite b) p) := by
  have h := HalfTurn.pinpoint Int.le_refl (fun _ _ => Int.le_antisymm) (faith t) (flip b) α p
  unfold pins
  simp only [view]
  exact h

theorem point (t : b ≠ (0,0)) (p : Point) (α : Color) :
    hits (reads α) S (place α b p,place α (opposite b) p) ↔ S p :=
  JointHit.read (narrow t p α)

end Xinghan.Joint.GridWindow
