import ThirteenHexagonUnit

/-! 三处以内的邻点只能留下一个入口和一个出口。 -/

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


variable {r : V} {R : V → V → Int}

def thin (E : List (Edge V)) (x : V) :=
  ∀ a b c d, flow E x a ≠ 0 → flow E x b ≠ 0 → flow E x c ≠ 0 → flow E x d ≠ 0 →
    ¬[a,b,c,d].Nodup

theorem thin.unique (v : balanced E) (q : unitFlow E) (t : thin E x)
    (m : 0 < flow E x y) (n : 0 < flow E x z) : y = z := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,h⟩ := back_in v m
  obtain ⟨b,g,k⟩ := second_in v q m n ne h
  apply t y z a b (Int.ne_of_gt m) (Int.ne_of_gt n) (Int.ne_of_lt h) (Int.ne_of_lt k)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind only

theorem swap_sum (E : List (Edge V)) (g : skew W) :
    total (E.map Prod.swap) W = -total E W := by
  induction E with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons,Prod.swap_prod_mk,total_cons,ih]
    have := g b a
    omega

theorem swap_flow (E : List (Edge V)) (x y : V) :
    flow (E.map Prod.swap) x y = flow E y x := by
  have k := flow_skew E x y
  unfold flow at *
  rw [swap_sum _ (unit_skew x y)]
  omega

theorem thin.unique_in (v : balanced E) (q : unitFlow E) (t : thin E x)
    (m : 0 < flow E y x) (n : 0 < flow E z x) : y = z := by
  have v' : balanced (E.map Prod.swap) := by
    intro i
    unfold out
    rw [swap_sum _ (diff_skew _)]
    change -out E _ = _
    rw [v i,Int.neg_zero]
  have q' : unitFlow (E.map Prod.swap) := by
    intro a b
    rw [swap_flow]
    exact q b a
  have t' : thin (E.map Prod.swap) x := by
    intro a b c d
    simp only [swap_flow]
    exact fun p r s k => t a b c d (reverse_flow p) (reverse_flow r) (reverse_flow s) (reverse_flow k)
  exact thin.unique v' q' t' (y := y) (z := z) (by rwa [swap_flow]) (by rwa [swap_flow])

end Xinghan.Joint.Hexagon
