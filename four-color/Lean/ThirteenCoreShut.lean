import ThirteenCorePrune

/-! 沿共边传播。任意一批出现，只要封闭于共边相邻且不接触五圈，就能整批删掉。 -/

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

variable {D₀ : Face V → Prop}

theorem untouched (h : ∀ t ∈ fs, D₀ t → ¬uses t x y) :
    flow ((prune fs D₀).flatMap sides) x y = flow (fs.flatMap sides) x y := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    have q := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    rw [flow_head]
    by_cases d : D₀ t
    · have e : prune (t :: fs) D₀ = prune fs D₀ := by simp [prune,d]
      rw [e,q,unused (h _ List.mem_cons_self d),Int.zero_add]
    have e : prune (t :: fs) D₀ = t :: prune fs D₀ := by simp [prune,d]
    rw [e,flow_head,q]

theorem shorter {u} (m : u ∈ fs) (d : D₀ u) : (prune fs D₀).length < fs.length := by
  unfold prune
  induction fs with
  | nil => cases m
  | cons t fs ih =>
    have g := List.length_filter_le (fun s => decide (¬D₀ s)) fs
    rcases List.mem_cons.mp m with rfl|h
    · simp only [List.filter_cons,decide_eq_true_eq,d,not_true_eq_false,ite_false,
        List.length_cons]
      omega
    have := ih h
    rw [List.length_cons,List.filter_cons]
    split
    · rw [List.length_cons]; omega
    omega

def shut (fs : List (Face V)) (Y : Seat → V) (D₀ : Face V → Prop) :=
  ∀ t ∈ fs, D₀ t → ∀ x y, uses t x y → flow (border Y) x y = 0 ∧
    ∀ r ∈ fs, uses r x y → D₀ r

theorem shut.shrink (q : Surface G.edge Y fs) (bd : oriented (border Y))
    (h : shut fs Y D₀) : Surface G.edge Y (prune fs D₀) := by
  apply by_flow bd (fun _ m => q.1 _ (in_prune.mp m).1)
  intro x y
  by_cases g : ∃ t ∈ fs, D₀ t ∧ uses t x y
  · obtain ⟨t,m,k,r⟩ := g
    obtain ⟨z,w⟩ := h _ m k _ _ r
    rw [z]
    exact vacuous (fun _ p f => (in_prune.mp p).2 (w _ (in_prune.mp p).1 f))
  rw [untouched (fun _ m p f => g ⟨_,m,p,f⟩)]
  exact side_sum q (unit_skew x y)

theorem shut.empty (q : Surgery.minimum G Y fs) (bd : oriented (border Y))
    (h : shut fs Y D₀) : ∀ t ∈ fs, ¬D₀ t :=
  fun _ m d => Nat.not_lt_of_le (q.2 _ (h.shrink q.1 bd)) (shorter m d)
end Xinghan.Joint.Core
