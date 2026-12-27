import ThirteenLinkageMark

/-! 在表中出现的邻边之间必有相接的角。 -/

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

theorem mark.coherent (ok : ∀ t ∈ fs, realFace G t) (f : forest G A)
    (p : A z) (q : apart fs z K) :
    coherent fs A (mark G A z K) := by
  intro t m d x y a h r n k
  obtain ⟨tx,ty⟩ := ends_of_use h
  obtain ⟨rx,ry⟩ := ends_of_use k
  by_cases e : x = z
  · subst x
    have ne : y ≠ z := by
      rintro rfl
      exact G.irr _ (used_real ok m h)
    exact (mark.at_center G A q n rx ry ne).mpr ((mark.at_center G A q m tx ty ne).mp d)
  exact (mark.off_center ok f p q n rx a e).mpr ((mark.off_center ok f p q m tx a e).mp d)

theorem active_link (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (f : forest (cut G v) A) (g : forest (cut G v) (fun i => ¬A i))
    (rim : along Y A) (p : A z)
    (one : ∃ u, Support.touches fs z u ∧ K u) (two : ∃ u, Support.touches fs z u ∧ ¬K u) :
    ∃ u w, K u ∧ ¬ K w ∧ (CyclicFace fs u z w ∨ CyclicFace fs u w z) := by
  apply Classical.byContradiction
  intro no
  have q : apart fs z K := no
  have c := mark.coherent m.1.1 f p q
  obtain ⟨a,⟨t,b,e⟩,h⟩ := one
  obtain ⟨d,⟨r,l,k⟩,n⟩ := two
  have an : a ≠ z := by rintro rfl; exact (cut G v).irr _ (used_real m.1.1 b e)
  have dn : d ≠ z := by rintro rfl; exact (cut G v).irr _ (used_real m.1.1 l k)
  have mark₁ := (mark.at_center (cut G v) A q b (ends_of_use e).1 (ends_of_use e).2 an).mpr h
  exact n ((mark.at_center (cut G v) A q l (ends_of_use k).1 (ends_of_use k).2 dn).mp
    (c.constant w m g rim b l mark₁))

end Xinghan.Joint.Linkage
