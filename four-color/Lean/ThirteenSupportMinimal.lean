import ThirteenSupportQuiet

/-! 最短表不含非空且逐边净量为零的子表。 -/

namespace Xinghan.Joint.Support

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface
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

variable {D₀ : Face V → Prop} {t r : Face V}

noncomputable def take (fs : List (Face V)) (D₀ : Face V → Prop) :=
  fs.filter (fun t => decide (D₀ t))

theorem belongs : t ∈ take fs D₀ ↔ t ∈ fs ∧ D₀ t := by simp [take]

theorem combined (fs : List (Face V)) (D₀ : Face V → Prop) (x y : V) :
    flow (fs.flatMap sides) x y = flow ((take fs D₀).flatMap sides) x y +
      flow ((prune fs D₀).flatMap sides) x y := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    by_cases k : D₀ t
    · have g : take (t :: fs) D₀ = t :: take fs D₀ := by simp [take,k]
      have z : prune (t :: fs) D₀ = prune fs D₀ := by simp [prune,k]
      rw [g,z,flow_head,flow_head,ih]
      omega
    have g : take (t :: fs) D₀ = take fs D₀ := by simp [take,k]
    have z : prune (t :: fs) D₀ = t :: prune fs D₀ := by simp [prune,k]
    rw [g,z,flow_head,flow_head,ih]
    omega

def minimalFlow (fs : List (Face V)) :=
  ∀ D : Face V → Prop, (∀ x y, flow ((take fs D).flatMap sides) x y = 0) → ∀ t ∈ fs, ¬D t

theorem minimalFlow.of_min (q : Surgery.minimum G Y fs) (bd : oriented (border Y)) :
    minimalFlow fs := by
  intro D z t m h
  have surf : Surface G.edge Y (prune fs D) := by
    apply by_flow bd (fun _ k => q.1.1 _ (in_prune.mp k).1)
    intro a b
    have w := combined fs D a b
    rw [z,Int.zero_add] at w
    exact w.symm.trans (side_sum q.1 (unit_skew _ _))
  exact Nat.not_lt_of_le (q.2 _ surf) (shorter m h)

theorem minimalFlow.front (p : minimalFlow fs) (a b : V)
    (g : flow (sides r) a b ≠ 0) (away : ∀ t ∈ fs, ¬uses t a b) :
    minimalFlow (r :: fs) := by
  intro D z
  have off : ¬D r := by
    intro d
    have e : take (r :: fs) D = r :: take fs D := by simp [take,d]
    have m := z a b
    rw [e,flow_head,vacuous (fun _ k => away _ (belongs.mp k).1),Int.add_zero] at m
    exact g m
  simp [take,off] at z
  intro i l
  rcases List.mem_cons.mp l with rfl|h
  · exact off
  exact p D z i h
end Xinghan.Joint.Support
