import ThirteenLinkageFork

/-! 若邻点间没有跨组角，那么每个三角形在该点处的标记无歧义。 -/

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

def apart (fs : List (Face V)) (z : V) (K : V → Prop) :=
  ¬∃ u w, K u ∧ ¬ K w ∧ (CyclicFace fs u z w ∨ CyclicFace fs u w z)

theorem around (m : t ∈ fs) (g : has t z) (h : has t x) (k : has t y)
    (a : x ≠ z) (b : y ≠ z) (c : x ≠ y) : CyclicFace fs x z y ∨ CyclicFace fs x y z := by
  obtain ⟨i,j,l⟩ := t
  simp only [CyclicFace,has] at *
  grind only

def mark (G : Graph V) (A : V → Prop) (z : V) (K : V → Prop) (t : Face V) :=
  if has t z then ∃ x, has t x ∧ x ≠ z ∧ K x
  else ∃ x, has t x ∧ A x ∧ branch G A z K x

theorem mark.at_center (G : Graph V) (A : V → Prop)
    (q : apart fs z K) (m : t ∈ fs) (g : has t z) (h : has t x) (a : x ≠ z) :
    mark G A z K t ↔ K x := by
  rw [mark,ite_eq_left g]
  constructor
  · rintro ⟨i,u,k,d⟩
    apply Classical.byContradiction
    intro n
    have ix : i ≠ x := fun y => n (y ▸ d)
    exact q ⟨i,x,d,n,around m g u h k a ix⟩
  exact fun p => ⟨x,h,a,p⟩

theorem mark.off_center (ok : ∀ t ∈ fs, realFace G t) (f : forest G A)
    (p : A z) (q : apart fs z K) (m : t ∈ fs) (h : has t x) (r : A x) (a : x ≠ z) :
    mark G A z K t ↔ branch G A z K x := by
  by_cases g : has t z
  · rw [mark.at_center G A q m g h a,branch.inner f p (used_real ok m (use_of_ends g h a.symm)) r]
  rw [mark,ite_eq_right g]
  constructor
  · rintro ⟨i,u,_,d⟩
    by_cases n : i = x
    · exact n ▸ d
    exact d.step (used_real ok m (use_of_ends u h n)) r a
  exact fun v => ⟨x,h,r,v⟩

end Xinghan.Joint.Linkage
