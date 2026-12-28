import FourteenChambersResult

/-! 一个顶点占一处，每个三角形另附一个空位。只记直连或交叉所生成的等价关系。 -/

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

abbrev Slot (V : Type) := Sum V (V × V × V)

def vertex (x : V) : Slot V := .inl x

def gap (x y z : V) : Slot V := .inr (x,y,z)

def here (x y z : V) (a : Slot V) :=
  a = vertex x ∨ a = vertex y ∨ a = vertex z ∨ a = gap x y z

def present (G : Graph V) (a : Slot V) := ∃ x y z, tri G x y z ∧ here x y z a

inductive joined (G : Graph V) (R : V → V → Prop) : Slot V → Slot V → Prop where
  | refl (p) : joined G R p p
  | symm {p q} : joined G R p q → joined G R q p
  | trans {p q r} : joined G R p q → joined G R q r → joined G R p r
  | swap {x y z : V} : tri G x y z → joined G R (gap x y z) (gap y x z)
  | roll {x y z : V} : tri G x y z → joined G R (gap x y z) (gap y z x)
  | direct {x y z w : V} : tri G x y z → tri G x y w → ¬ R z w →
      joined G R (vertex z) (vertex w)
  | equal {x y z w : V} : tri G x y z → tri G x y w → ¬ R z w →
      joined G R (gap x y z) (gap x y w)
  | cross {x y z w : V} : tri G x y z → tri G x y w → R z w →
      joined G R (vertex z) (gap x y w)
  | back {x y z w : V} : tri G x y z → tri G x y w → R z w →
      joined G R (gap x y z) (vertex w)

def field (G : Graph V) (R : V → V → Prop) (p : Slot V → L) :=
  ∀ ⦃a b⦄, joined G R a b → p a = p b

variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}

def cluster (G : Graph V) (R : V → V → Prop) (p : Slot V) := joined G R p

theorem together : cluster G R i₁ = cluster G R i₂ ↔ joined G R i₁ i₂ := by
  constructor
  · intro h
    have k : cluster G R i₂ i₂ := .refl _
    rw [← h] at k
    exact k
  intro t
  exact funext fun _ => propext ⟨fun e => t.symm.trans e,fun e => t.trans e⟩

theorem canonical (G : Graph V) (R : V → V → Prop) : field G R (cluster G R) :=
  fun _ _ t => together.mpr t

theorem field.map (h : field G R p) (f : L → M) : field G R (f ∘ p) :=
  fun _ _ t => congrArg f (h t)

end Xinghan.Joint.Wiring
