import ThirteenCalibrationLower

/-! 每个表外连通分量最多选两名代表。若附件中有相同标记，优先选用这个标记。 -/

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

noncomputable def pick (A : V → Prop) (base : V) :=
  if p : ∃ a, A a then Classical.choose p else base

theorem picked (A : V → Prop) (base : V) (p : ∃ a, A a) : A (pick A base) := by
  rw [pick,dite_eq_left p]
  exact Classical.choose_spec p

noncomputable def select (A J : V → Prop) (base : V) (P : Prop) :=
  pick (fun u => A u ∧ (J u ↔ P)) (pick A base)

theorem select_in (J : V → Prop) (base : V) (P : Prop) (k : ∃ i, A i) :
    A (select A J base P) := by
  by_cases p : ∃ u, A u ∧ (J u ↔ P)
  · exact (picked _ _ p).1
  unfold select
  rw [pick,dite_eq_right p]
  exact picked _ _ k

theorem select_void (J : V → Prop) (base : V) (P : Prop) (k : ¬∃ i, A i) :
    select A J base P = base := by
  have n : ¬∃ i, A i ∧ (J i ↔ P) := fun ⟨i,h,_⟩ => k ⟨_,h⟩
  unfold select
  rw [pick,dite_eq_right n,pick,dite_eq_right k]

theorem select_match (base : V) (k : ∃ i, A i ∧ (J i ↔ P)) :
    J (select A J base P) ↔ P := (picked _ _ k).2

noncomputable def sendTo (G : Graph V) (fs : List (Face V)) (J : V → Prop) (base a : V) :=
  if Seen fs a then a else select (attached G fs a) J base (J a)

theorem send_fixed (G : Graph V) (J : V → Prop) (base : V) (m : Seen fs a) :
    sendTo G fs J base a = a := ite_eq_left m

end Xinghan.Joint.Compare
