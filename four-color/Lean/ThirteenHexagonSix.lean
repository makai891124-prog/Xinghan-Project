import ThirteenHexagonThin

/-! 双向抵消后，只统计流量非零的物理端点。 -/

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

def point (E : List (Edge V)) (x : V) := ∃ y, flow E x y ≠ 0

def small (E : List (Edge V)) := ∃ l : List V, l.length ≤ 6 ∧ ∀ x, point E x → x ∈ l

structure six (E : List (Edge V)) (h : V → Bool) : Prop where
  bound : small E
  even : balanced E
  one : unitFlow E
  colors : ∀ x y, flow E x y ≠ 0 → h x ≠ h y
  triple : ∀ i, ∃ l : List V, l.length = 3 ∧ l.Nodup ∧ ∀ x ∈ l, point E x ∧ h x = i

theorem six.no_four (q : six E h) (i : Bool) (g : L.Nodup)
    (m : ∀ x ∈ L, point E x ∧ h x = i) : L.length ≤ 3 := by
  obtain ⟨l,e,n,p⟩ := q.triple (!i)
  obtain ⟨s,b,k⟩ := q.bound
  have sub : L ++ l ⊆ s := by
    intro x t
    exact k _ ((List.mem_append.mp t).elim (fun a => (m _ a).1) (fun a => (p _ a).1))
  have d : (L ++ l).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨g,n,?_⟩
    rintro x a _ z rfl
    have w := (m x a).2.symm.trans (p x z).2
    cases i <;> contradiction
  have t := d.length_le_of_subset sub
  rw [List.length_append] at t
  omega

theorem six.thin (q : six E h) (x : V) : Hexagon.thin E x := by
  intro a b c d u v g f n
  apply Nat.not_succ_le_self 3
  refine q.no_four (!h x) n ?_
  intro z m
  have k : flow E x z ≠ 0 := by
    simp only [List.mem_cons,List.not_mem_nil] at m
    grind only
  exact ⟨⟨_,reverse_flow k⟩,Bool.eq_not_of_ne (q.colors _ _ k).symm⟩

theorem six.exhaust (q : six E h) (e : L.length = 3) (g : L.Nodup)
    (k : point E x) (m : ∀ y ∈ L, point E y ∧ h y = h x) : x ∈ L := by
  apply Classical.byContradiction
  intro n
  have t := q.no_four (h x) (List.nodup_cons.mpr ⟨n,g⟩)
    (fun i c => (List.mem_cons.mp c).elim (by rintro rfl; exact ⟨k,rfl⟩) (m i))
  rw [List.length_cons,e] at t
  contradiction

end Xinghan.Joint.Hexagon
