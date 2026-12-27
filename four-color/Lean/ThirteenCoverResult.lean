import ThirteenCoverForm

/-! 每条实边最多占两行。非势差的边读数至少在两行中被检出。 -/

namespace Xinghan.Joint.Cover

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}

theorem book.atlas_of (b : book G s rows) (u : Supports G s) (pl : Planar G)
    (r : resilient G s) (g : broad G s) : atlas G (rows.map total) := by
  constructor
  · intro t m
    obtain ⟨D,h,rfl⟩ := List.mem_map.mp m
    exact travel_valid (b.ring D h).closed.choose_spec
  · intro i j
    rw [mass_map]
    exact b.budget u pl g i j
  intro W p bad
  obtain ⟨D,E,h,l,q,k,ne⟩ := detect_twice u r g p bad
  obtain ⟨A,m,a,c⟩ := b.read p h q
  obtain ⟨B,n,d,e⟩ := b.read p l k
  have neq : A ≠ B := by rintro rfl; exact ne (a.symm.trans d)
  rw [mass_map]
  have w := mass_pair (f := fun D => signal (total D W)) m n neq
  simpa only [signal,c,e,ite_false] using w

theorem get_atlas (u : Supports G s) (pl : Planar G) (r : resilient G s)
    (g : broad G s) : ∃ fs, atlas G fs := by
  obtain ⟨rows,h⟩ := get_book u
  exact ⟨_,h.atlas_of u pl r g⟩

end Xinghan.Joint.Cover
