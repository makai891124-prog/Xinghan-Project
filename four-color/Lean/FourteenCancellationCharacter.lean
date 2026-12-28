import FourteenAdjacencySumResult

/-! 将同一点各处的出现放回一行。逐行偶数推出任何共同标价的内积均为偶数。 -/

namespace Xinghan.Joint.Cancellation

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum


theorem field_sum (nd : s.Nodup) (m : q ∈ switchCube s) (h : balanced D W) :
    total D (atEnd W q) % 2 = 0 := by
  induction s generalizing q with
  | nil =>
    have q₀ := List.mem_singleton.mp m
    subst q
    have z : atEnd W (fun _ => false) = fun _ _ => 0 := by funext x y; simp [atEnd,one]
    rw [z,total_zero]; rfl
  | cons v s ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp m with j|j
    · exact ih nd j
    obtain ⟨t,n,rfl⟩ := List.mem_map.mp j
    rw [raise (cube_off n fresh)]
    have u := h v
    have r := ih nd n
    omega

theorem pair (a : inside s D) (nd : s.Nodup) (h : balanced D W) (q : V → Bool) :
    total D (atEnd W q) % 2 = 0 := by
  obtain ⟨t,n,e⟩ := cube_matches s q
  have r : total D (atEnd W t) = total D (atEnd W q) := by
    apply total_on
    intro x y m
    obtain ⟨i,j⟩ := a x y m
    simp only [atEnd,e x i,e y j]
  rw [← r]
  exact field_sum nd n h

theorem local_sum (h : evenEdges D W) : total D W % 2 = 0 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have u := h x y List.mem_cons_self
    have r := ih fun i j m => h i j (List.mem_cons_of_mem _ m)
    rw [total_cons]; omega

theorem length_even (a : inside s D) (nd : s.Nodup) (d : closed D)
    (k : kernel D p) (h : proper D p q) : D.length % 2 = 0 := by
  have r := local_sum (lift h)
  unfold equation at r
  rw [total_add,total_add,repeat_one] at r
  have u := pair a nd k q
  have w := pair a nd d (base p q)
  omega

end Xinghan.Joint.Cancellation
