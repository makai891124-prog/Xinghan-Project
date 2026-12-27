import ThirteenCoreUnit

/-! 删去一批面，未触及的边保留原来的净次数。 -/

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

variable {t : Face V} {D₀ : Face V → Prop}

def uses (t : Face V) (x y : V) := (x,y) ∈ sides t ∨ (y,x) ∈ sides t

def swings (t : Face V) (a x y : V) :=
  t = (a,x,y) ∨ t = (x,y,a) ∨ t = (y,a,x)

theorem uses.parts (h : uses t x y) : ∃ a, swings t a x y ∨ swings t a y x := by
  obtain ⟨i,j,k⟩ := t
  simp only [uses,sides,List.mem_cons,Prod.mk.injEq,List.not_mem_nil] at h
  by_cases f : (x = i ∧ y = j) ∨ (y = i ∧ x = j)
  · exact ⟨k,by unfold swings; grind only⟩
  by_cases g : (x = j ∧ y = k) ∨ (y = j ∧ x = k)
  · exact ⟨i,by unfold swings; grind only⟩
  exact ⟨j,by unfold swings; grind only⟩

theorem swings.face (h : swings t a x y) (m : t ∈ fs) : CyclicFace fs a x y := by
  rcases h with rfl|rfl|rfl
  · exact .inl m
  · exact .inr (.inl m)
  exact .inr (.inr m)

theorem uses.at_corner (h : uses t x y) (m : t ∈ fs) (q : Surface G.edge Y fs) :
    G.edge x y ∧ ∃ a, corner G fs x y a ∧ (swings t a x y ∨ swings t a y x) := by
  obtain ⟨a,r|r⟩ := h.parts
  · have f := r.face m
    exact ⟨(read_cyclic q f).2.1,a,corner.of_face q f,.inl r⟩
  have f := r.face m
  exact ⟨G.symm (read_cyclic q f).2.1,a,(corner.of_face q f).flip,.inr r⟩

theorem unused (h : ¬uses t x y) : flow (sides t) x y = 0 := by
  apply Classical.byContradiction
  exact fun n => h (net_mem n)

noncomputable def prune (fs : List (Face V)) (D₀ : Face V → Prop) :=
  fs.filter (fun t => decide (¬D₀ t))

theorem in_prune : t ∈ prune fs D₀ ↔ t ∈ fs ∧ ¬D₀ t := by simp [prune]

theorem flow_head (t : Face V) (fs : List (Face V)) (x y : V) :
    flow ((t :: fs).flatMap sides) x y = flow (sides t) x y + flow (fs.flatMap sides) x y := by
  simp only [flow,List.flatMap_cons,total_append]

theorem vacuous (h : ∀ t ∈ fs, ¬uses t x y) : flow (fs.flatMap sides) x y = 0 := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [flow_head,unused (h _ List.mem_cons_self),ih (fun _ p => h _ (List.mem_cons_of_mem _ p))]
    rfl
end Xinghan.Joint.Core
