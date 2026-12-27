import ThirteenHexagonNext

/-! 不允许四步提前闭合。 -/

namespace Xinghan.Joint.Hexagon

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible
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


variable {r i₀ : V} {L : List V}

theorem six.no_square (q : six E h) (u : 0 < flow E a b) (v : 0 < flow E b c)
    (w : 0 < flow E c d) (m : 0 < flow E d e) : a ≠ e := by
  rintro rfl
  have ac := q.two u v
  have bd := q.two v w
  have n := not_reverse v w
  obtain ⟨x,⟨r,p⟩,j,xa,xc⟩ := q.extra a c
  obtain ⟨y,k⟩ := outgoing q.even p
  obtain ⟨z,l⟩ := q.prev k
  have yz := (not_reverse l k).symm
  have by₀ : b ≠ y := by rintro rfl; exact xa (q.in_eq k u)
  have dy : d ≠ y := by rintro rfl; exact xc (q.in_eq k w)
  have bz : b ≠ z := by rintro rfl; exact xc (q.out_eq l v)
  have dz : d ≠ z := by rintro rfl; exact xa (q.out_eq l m)
  have cy : h y = h b := by
    have r := Bool.eq_not_of_ne (q.colors _ _ (Int.ne_of_gt k)).symm
    rwa [j,←Bool.eq_not_of_ne (q.colors _ _ (Int.ne_of_gt u)).symm] at r
  have cz := (q.two l k).trans cy
  have pb : point E b := ⟨_,Int.ne_of_gt v⟩
  have pd : point E d := ⟨_,Int.ne_of_gt m⟩
  have py : point E y := ⟨_,reverse_flow (Int.ne_of_gt k)⟩
  have pz : point E z := ⟨_,Int.ne_of_gt l⟩
  have n₁ : [b,d,y,z].Nodup := by simp [n,by₀,bz,dy,dz,yz]
  apply Nat.not_succ_le_self 3
  refine q.no_four (h b) n₁ ?_
  intro i h
  simp only [List.mem_cons,List.not_mem_nil] at h
  grind only

end Xinghan.Joint.Hexagon
