import FourteenWiringRecord

/-! 任意读数有四个不同值，就已经迫使四簇分离。一般四色命题只剩相接图中的分离存在性。 -/

namespace Xinghan.Joint.Wiring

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
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}

theorem fourth (a : Proper G.edge g) (t : tri G x y z) : (page (record g) x y z).Nodup := by
  have i := a _ _ t.1
  have j := a _ _ t.2.1
  have k := a _ _ t.2.2
  have w := omits (g x) (g y) (g z)
  simp [page,vertex,gap,record,i,j,k.symm,w.1.symm,w.2.1.symm,w.2.2.symm]

theorem splits (h : field G R p) (t : tri G x y z) (k : (page p x y z).Nodup) :
    apart G R := by
  have e : ∀ a b, cluster G R a = cluster G R b → p a = p b :=
    fun _ _ u => h (together.mp u)
  refine ⟨x,y,z,t,?_⟩
  simp [page] at k ⊢
  grind only

theorem exact (m : net G) : apart G R ↔ ∃ g, realizes G R g := by
  refine ⟨decode m,?_⟩
  rintro ⟨g,h⟩
  obtain ⟨x,y,z,t⟩ := m.start
  exact splits (emitted h) t (fourth h.1 t)

theorem equivalence (m : net G) : Colorable G.edge ↔ ∃ R, apart G R := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨fun z w => g z ≠ g w,(exact m).mpr ⟨g,h,fun _ _ _ _ _ _ => Iff.rfl⟩⟩
  rintro ⟨_,a⟩
  obtain ⟨g,h⟩ := decode m a
  exact ⟨g,h.1⟩

def free_problem := ∀ (V : Type) (G : Graph V) (s : List V),
  Planar G → Supports G s → net G → ∃ R, apart G R

theorem four_iff_free : FourColor ↔ free_problem := by
  constructor
  · exact fun h V G s pl u m => (equivalence m).mp (h V G s pl u)
  intro h
  apply Completion.four_iff_exit.mpr
  intro V G s v Y fs m
  have t := Chambers.network m
  exact (double_iff m.wheel.rim rfl).mpr
    ((equivalence t).mpr (h V G s m.wheel.planar m.supp t))

end Xinghan.Joint.Wiring
