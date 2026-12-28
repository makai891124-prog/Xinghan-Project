import FourteenVacancyRequired

/-! 任意字母表的充要条件，以及只用指定、避让与一张校准面的等价命题。 -/

namespace Xinghan.Joint.Vacancy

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
open Xinghan.Joint.Reading (faithful avoids)
variable {F : V → V → V → L} {α β : L}

theorem exact (m : net G) : valid G F ↔ ∃ g, represents G F g :=
  ⟨fun h => recover m (sufficient m h),fun ⟨_,a⟩ => required m a⟩

theorem readout (a : Proper G.edge g) :
    represents G (fun x y z => record g (gap x y z)) g :=
  ⟨a,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem broad (m : net G) (p : plain G F) (h : consistent G F) (j : avoids_own G F)
    (k : ¬∃ i l, ∀ x y z, tri G x y z → F x y z = i ∨ F x y z = l) :
    ∃ g, represents G F g := by
  apply recover m
  apply Reading.rich m (compatible p h) (avoids p h j)
  obtain ⟨x,y,z,t⟩ := m.start
  let down : Sum L (V → Prop) → L := Sum.elim id (fun _ => F x y z)
  rintro ⟨i,l,r⟩
  refine k ⟨down i,down l,fun a b c n => ?_⟩
  change down (read G F (gap a b c)) = down i ∨ down (read G F (gap a b c)) = down l
  exact (r _ _ _ n).imp (congrArg down) (congrArg down)

def feasible (G : Graph V) := ∃ (L : Type) (F : V → V → V → L), valid G F

theorem free_names (m : net G) : Colorable G.edge ↔ feasible G := by
  constructor
  · rintro ⟨g,a⟩
    exact ⟨Color,_,required m (readout a)⟩
  rintro ⟨_,_,h⟩
  obtain ⟨g,p⟩ := (exact m).mp h
  exact ⟨g,p.1⟩

def target := ∀ (V : Type) (G : Graph V) (s : List V),
  Planar G → Supports G s → net G → feasible G

theorem four_iff_reports : FourColor ↔ target := by
  rw [four_iff_free]
  exact ⟨fun h V G s a b m => (free_names m).mp ((Wiring.equivalence m).mpr (h V G s a b m)),
    fun h V G s a b m => (Wiring.equivalence m).mp ((free_names m).mpr (h V G s a b m))⟩

end Xinghan.Joint.Vacancy
