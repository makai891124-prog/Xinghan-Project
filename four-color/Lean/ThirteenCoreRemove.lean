import ThirteenCoreSpread

/-! 两张取向相反的面可以同时去掉。按实际出现的三元组操作，不把列表预设成集合。 -/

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

variable {t r : Face V}

theorem pick_turn (p : CyclicFace fs a x y) : ∃ t ∈ fs, swings t a x y := by
  rcases p with h|h|h
  · exact ⟨_,h,.inl rfl⟩
  · exact ⟨_,h,.inr (.inl rfl)⟩
  exact ⟨_,h,.inr (.inr rfl)⟩

theorem swings.sum (k : swings t a x y) (W : V → V → Int) :
    total (sides t) W = W a x + W x y + W y a := by
  rcases k with rfl|rfl|rfl <;> simp [sides,total] <;> omega

theorem opposite_sum (m : swings t a x y) (n : swings r a y x) (W : V → V → Int)
    (s : skew W) : total (sides t) W + total (sides r) W = 0 := by
  rw [m.sum,n.sum]
  have := s a x
  have := s x y
  have := s y a
  omega

theorem peel_face (h : t ∈ fs) (W : V → V → Int) :
    total (fs.flatMap sides) W =
      total (sides t) W + total ((fs.erase t).flatMap sides) W := by
  have m := (List.perm_cons_erase h).flatMap_right sides
  rw [perm_total m,List.flatMap_cons,total_append]

theorem remove_two (q : Surface G.edge Y fs) (bd : oriented (border Y))
    (m : t ∈ fs) (n : r ∈ fs.erase t) (p : swings t a x y) (z : swings r a y x) :
    Surface G.edge Y ((fs.erase t).erase r) := by
  apply by_flow bd (fun _ k => q.1 _ (List.mem_of_mem_erase (List.mem_of_mem_erase k)))
  intro i j
  have k := side_sum q (unit_skew i j)
  rw [peel_face m,peel_face n] at k
  have := opposite_sum p z _ (unit_skew i j)
  unfold flow
  omega
end Xinghan.Joint.Core
