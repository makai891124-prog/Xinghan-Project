import ThirteenSupportPart

/-! 从标记得到可见子图中的实际路，再利用不可替代性读回所有可见同层边。 -/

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

theorem touched_flip (p : touches fs x y) : touches fs y x := by
  obtain ⟨t,h,m⟩ := p
  exact ⟨_,h,Or.symm m⟩

theorem touched_seen (p : touches fs x y) : Seen fs x := by
  obtain ⟨t,h,m⟩ := p
  exact seen_of_part h (ends_of_use m).1

def support (G : Graph V) (fs : List (Face V)) : Graph V where
  edge a b := G.edge a b ∧ touches fs a b
  symm h := ⟨G.symm h.1,touched_flip h.2⟩
  irr x h := G.irr x h.1

theorem all_join (q : minimalFlow fs) (ok : ∀ t ∈ fs, realFace G t)
    (f : forest G (fun i => ¬A i))
    (bd : ∀ x y, A x → flow (fs.flatMap sides) x y ≠ 0 → Walk (support G fs).edge A u x)
    (m : Seen fs a) (n : Seen fs b) (r : A a) (s : A b) :
    Walk (support G fs).edge A a b := by
  have k {i} (p : Seen fs i) (g : A i) : Walk (support G fs).edge A u i := by
    apply all_reached q ok f bd _ p g
    rintro x y _ t ⟨d,m,h⟩ w
    exact w.step (.inl ⟨used_real ok m h,_,m,h⟩) t
  exact (reverse_walk (k m r)).append (k n s)

theorem every_edge (f : forest G A) (e : G.edge x y) (a : A x) (b : A y)
    (p : Walk (support G fs).edge A x y) : touches fs x y := by
  apply Classical.byContradiction
  intro no
  apply f _ _ e a b
  refine keep_walk (G := support G fs) ?_ p
  rintro i j ⟨m,h⟩
  refine ⟨m,?_,?_⟩
  · rintro ⟨rfl,rfl⟩
    exact no h
  rintro ⟨rfl,rfl⟩
  exact no (touched_flip h)

theorem inside_support (p : Walk (support G fs).edge A x y) (m : Seen fs x) :
    Walk G.edge (fun i => Seen fs i ∧ A i) x y := by
  induction p with
  | start a => exact .start ⟨m,a⟩
  | step _ e a ih =>
    have g := undirect (G := support G fs) e
    exact ih.step (.inl g.1) ⟨touched_seen (touched_flip g.2),a⟩
end Xinghan.Joint.Support
