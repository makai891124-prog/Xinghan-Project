import ThirteenCompareMixed

/-! 恰有一个标记点的面贡献一个位置。对边表按出现次数计，不按端点对去重。 -/

namespace Xinghan.Joint.Compare

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {t t' : Face V} {π : V → V}

variable {cost : Face V → Int} {ts : List (Face V)}

variable {P : Prop} {base : V}

noncomputable def entry (J : V → Prop) (t : Face V) : Int :=
  (arc J (fun _ => True) t).length

theorem draw_length (J : V → Prop) (x y z : V) :
    (draw J (fun _ => True) x y z).length = if J x ∧ ¬J y ∧ ¬J z then 1 else 0 := by
  simp [draw]
  split <;> simp_all

theorem entry_eq (J : V → Prop) (a b c : V) :
    entry J (a,b,c) =
      (if J a ∧ ¬J b ∧ ¬J c then 1 else 0) +
      (if J b ∧ ¬J c ∧ ¬J a then 1 else 0) +
      (if J c ∧ ¬J a ∧ ¬J b then 1 else 0) := by
  simp only [entry,arc,List.length_append,draw_length,Int.natCast_add]
  have h (d : Prop) [Decidable d] : ((if d then 1 else 0 : Nat) : Int) =
      (if d then 1 else 0 : Int) := by split <;> rfl
  simp only [h]

theorem entry_unsigned (J : V → Prop) : unsigned (entry J) := by
  refine ⟨fun _ => Int.natCast_nonneg _,?_,?_⟩
  · intro a b c
    rw [entry_eq,entry_eq J b]
    omega
  intro a b c
  rw [entry_eq,entry_eq J b]
  have e (u v w : V) : (J u ∧ ¬J v ∧ ¬J w) = (J u ∧ ¬J w ∧ ¬J v) :=
    propext (by grind only)
  simp only [e a b c,e b c a,e c a b]
  omega

theorem entry_sum (J : V → Prop) (fs : List (Face V)) :
    (fs.map (entry J)).sum = ((Interface.trace fs J).length : Int) := by
  unfold Interface.trace
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [belt_cons,List.length_append,List.map_cons,List.sum_cons,Int.natCast_add,ih]
    rfl

end Xinghan.Joint.Compare
