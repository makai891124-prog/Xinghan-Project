import ThirteenCoreRemove

/-! 最短表中每个实际出现都沿正向贡献恰好一个单位。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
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

theorem same_cyclic_false {t : Face V} (m : swings t a x y) (n : swings t a y x)
    (p : a ≠ x) (q : a ≠ y) (r : x ≠ y) : False := by
  unfold swings at *
  grind only

theorem no_reverse (q : Surgery.minimum G Y fs) (bd : oriented (border Y))
    (m : CyclicFace fs a x y) (n : CyclicFace fs a y x) : False := by
  obtain ⟨t,h,k⟩ := pick_turn m
  obtain ⟨r,g,w⟩ := pick_turn n
  obtain ⟨ax,xy,ya⟩ := read_cyclic q.1 m
  have ge : r ∈ fs.erase t := by
    rcases List.mem_cons.mp ((List.perm_cons_erase h).mem_iff.mp g) with e|ok
    · subst r
      exact (same_cyclic_false k w (fun i => G.irr _ (i ▸ ax))
        (fun i => G.irr _ (i ▸ ya)) (fun i => G.irr _ (i ▸ xy))).elim
    exact ok
  have u := q.2 _ (remove_two q.1 bd h ge k w)
  have p := (List.perm_cons_erase h).length_eq
  have b := (List.perm_cons_erase ge).length_eq
  rw [List.length_cons] at p b
  omega

theorem positive_face (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : CyclicFace fs a x y) : charge fs a x y = 1 := by
  have f : 0 ≤ charge fs a x y :=
    one_way (fun n => no_reverse q (rim_clean w) m (mem_table.mp n))
  have := cyclic_unit w q m
  omega

theorem read_positive (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    CyclicFace fs a x y ↔ 0 < flow (linkTable fs a) x y := by
  constructor
  · intro t
    change 0 < charge fs a x y
    rw [positive_face w q t]
    omega
  exact fun t => mem_table.mp (positive_mem t)

theorem read_nonzero (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    registered fs a x y ↔ flow (linkTable fs a) x y ≠ 0 := by
  refine ⟨?_,charge.has⟩
  rintro (p|p)
  · exact Int.ne_of_gt ((read_positive w q).mp p)
  have := (read_positive w q).mp p
  have := flow_skew (linkTable fs a) y x
  omega
end Xinghan.Joint.Core
