import ThirteenCompareFold

/-! 只要投影的三个角同时出现两种标记，每个角就保留原来的标记，顺序也保留。 -/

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

def mixed (J : V → Prop) (t : Face V) :=
  ¬ ((J t.1 ↔ J t.2.1) ∧ (J t.1 ↔ J t.2.2))

def keeps (J : V → Prop) (π : V → V) (t : Face V) :=
  (J (π t.1) ↔ J t.1) ∧ (J (π t.2.1) ↔ J t.2.1) ∧ (J (π t.2.2) ↔ J t.2.2)

theorem send_matches (e : G.edge x y) (f : G.edge x z)
    (k : sendTo G fs J base x ≠ sendTo G fs J base y)
    (n : sendTo G fs J base x ≠ sendTo G fs J base z)
    (g : mixed J (mapped (sendTo G fs J base) (x,y,z))) :
    J (sendTo G fs J base x) ↔ J x := by
  by_cases p : Seen fs x
  · rw [send_fixed _ _ _ p]
  obtain ⟨u,t⟩ := send_both e p k
  have r := (send_both f p n).2
  rw [sendTo,ite_eq_right p]
  apply select_match
  apply Classical.byContradiction
  intro bad
  have a : ¬ (J (sendTo G fs J base x) ↔ J x) := fun h => bad ⟨_,u,h⟩
  have b : ¬ (J (sendTo G fs J base y) ↔ J x) := fun h => bad ⟨_,t,h⟩
  have c : ¬ (J (sendTo G fs J base z) ↔ J x) := fun h => bad ⟨_,r,h⟩
  apply g
  simp only [mapped]
  grind only

theorem send_keeps (m : realFace G t) (d : regular (sendTo G fs J base) t)
    (g : mixed J (mapped (sendTo G fs J base) t)) : keeps J (sendTo G fs J base) t := by
  obtain ⟨a,b,c⟩ := t
  exact ⟨send_matches m.1 (G.symm m.2.2) d.1 d.2.2.symm g,
    send_matches m.2.1 (G.symm m.1) d.2.1 d.1.symm (by simp only [mixed,mapped] at *; grind only),
    send_matches m.2.2 (G.symm m.2.1) d.2.2 d.2.1.symm (by simp only [mixed,mapped] at *; grind only)⟩

end Xinghan.Joint.Compare
