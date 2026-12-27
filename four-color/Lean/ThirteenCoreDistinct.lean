import ThirteenCoreThird

/-! 净次数与出现次数在最短面表中一致。每个顶点的有向邻边表无重复。 -/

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

theorem forward_pos (p : (x,y) ∈ E) (r : (y,x) ∉ E) : 0 < flow E x y := by
  have h := List.perm_cons_erase p
  have m := one_way (E := E.erase (x,y)) (a := x) (b := y) (fun t => r (List.mem_of_mem_erase t))
  have ne : x ≠ y := fun t => r (by subst y; exact p)
  have k : unitEdge x y x y = 1 := by simp [unitEdge,unitOf,ne]
  unfold flow at *
  rw [perm_total h,total_cons,k]
  omega

theorem nodup_if_one (h : ∀ x y, (x,y) ∈ E → (y,x) ∉ E ∧ flow E x y = 1) :
    E.Nodup := by
  induction E with
  | nil => exact List.nodup_nil
  | cons t E ih =>
    obtain ⟨a,b⟩ := t
    obtain ⟨n,f⟩ := h a b List.mem_cons_self
    have ne : a ≠ b := by rintro rfl; exact n List.mem_cons_self
    have m : (b,a) ∉ E := fun r => n (List.mem_cons_of_mem _ r)
    have u : unitEdge a b a b = 1 := by simp [unitEdge,unitOf,ne]
    have no : (a,b) ∉ E := by
      intro p
      have k := forward_pos p m
      unfold flow at f k
      rw [total_cons,u] at f
      omega
    refine List.nodup_cons.mpr ⟨no,ih ?_⟩
    intro x y p
    obtain ⟨r,q⟩ := h x y (List.mem_cons_of_mem _ p)
    have one : ¬(a = x ∧ b = y) := by rintro ⟨rfl,rfl⟩; exact no p
    have two : ¬(b = x ∧ a = y) := by rintro ⟨rfl,rfl⟩; exact m p
    have k : unitEdge x y a b = 0 := by simp [unitEdge,unitOf,one,two]
    unfold flow at q
    rw [total_cons,k,Int.zero_add] at q
    exact ⟨fun g => r (List.mem_cons_of_mem _ g),q⟩

theorem link_nodup (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (a : V) : (linkTable fs a).Nodup := by
  apply nodup_if_one
  intro x y p
  have m := mem_table.mp p
  exact ⟨fun n => no_reverse q (rim_clean w) m (mem_table.mp n),positive_face w q m⟩
end Xinghan.Joint.Core
