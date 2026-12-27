import ThirteenLinkageConstant

/-! 在一层树中删去一点，不同邻点的分支不能重新相接。 -/

namespace Xinghan.Joint.Linkage

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support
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

theorem avoid_at (x : V) (p : Walk G.edge (fun i => A i ∧ i ≠ z) a b) :
    Walk (skip G z x).edge A a b := by
  induction p with
  | start h => exact .start h.1
  | step g e t ih =>
    exact ih.step (.inl ⟨undirect e,fun h => g.ends.2 h.1,fun h => t.2 h.2⟩) t.1

theorem unique_fork (f : forest G A) (g : A z) (e : G.edge z x) (h : G.edge z y)
    (p : Walk G.edge (fun i => A i ∧ i ≠ z) x y) : x = y := by
  apply Classical.byContradiction
  intro n
  have d : z ≠ x := by rintro rfl; exact G.irr _ e
  have a := (reverse_walk p).ends.1
  have w : Walk (skip G z y).edge A z x :=
    .step (.start g) (.inl ⟨e,fun t => n t.2,fun t => d t.2.symm⟩) a
  exact f _ _ h g p.ends.1 (w.append (avoid_at y p))

def branch (G : Graph V) (A : V → Prop) (z : V) (K : V → Prop) (i : V) :=
  ∃ x, G.edge z x ∧ K x ∧ Walk G.edge (fun u => A u ∧ u ≠ z) x i

theorem branch.inner (f : forest G A) (g : A z) (e : G.edge z x) (h : A x) :
    branch G A z K x ↔ K x := by
  constructor
  · rintro ⟨i,j,k,p⟩
    exact unique_fork f g j e p ▸ k
  intro m
  exact ⟨x,e,m,.start ⟨h,by rintro rfl; exact G.irr _ e⟩⟩

theorem branch.step (b : branch G A z K x) (e : G.edge x y) (h : A y) (n : y ≠ z) :
    branch G A z K y := by
  obtain ⟨i,j,k,p⟩ := b
  exact ⟨_,j,k,p.step (.inl e) ⟨h,n⟩⟩

end Xinghan.Joint.Linkage
