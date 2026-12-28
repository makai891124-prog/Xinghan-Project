import FourteenReadingTwo

/-! 等价判据只检查空位与本页顶点相撞，以及空位是否至少分成三簇。 -/

namespace Xinghan.Joint.Reading

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}

theorem safe (h : faithful G R p) : avoids G p := by
  intro x y z t
  have n := h.2 _ _ _ t
  simp [page] at n
  grind only

def check (G : Graph V) :=
  apart G (straight V) ∨
    ∃ R, avoids G (cluster G R) ∧ ¬scarce G (cluster G R)

theorem criterion (m : net G) : Colorable G.edge ↔ check G := by
  rw [Wiring.equivalence m]
  constructor
  · rintro ⟨R,a⟩
    have h := of_apart m a
    by_cases k : scarce G (cluster G R)
    · exact .inl (close m h k)
    exact .inr ⟨R,safe h,k⟩
  rintro (a|⟨R,k,h⟩)
  · exact ⟨_,a⟩
  obtain ⟨x,y,z,t⟩ := m.start
  exact ⟨R,x,y,z,t,(rich m (canonical G R) k h).2 _ _ _ t⟩

def goal := ∀ (V : Type) (G : Graph V) (s : List V),
  Planar G → Supports G s → net G → check G

theorem four_iff_gaps : FourColor ↔ goal := by
  rw [four_iff_free]
  exact ⟨fun h V G s a b m => (criterion m).mp ((Wiring.equivalence m).mpr (h V G s a b m)),
    fun h V G s a b m => (Wiring.equivalence m).mp ((criterion m).mpr (h V G s a b m))⟩

end Xinghan.Joint.Reading
