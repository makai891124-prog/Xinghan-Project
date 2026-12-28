import FourteenReadingFactor

/-! 一个位置若在同页出现两次，且所有空位避开本页顶点，这个值就永远不能是空位。 -/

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

def avoids (G : Graph V) (p : Slot V → L) :=
  ∀ x y z, tri G x y z →
    p (vertex x) ≠ p (gap x y z) ∧ p (vertex y) ≠ p (gap x y z) ∧ p (vertex z) ≠ p (gap x y z)

def scarce (G : Graph V) (p : Slot V → L) :=
  ∃ i j, ∀ x y z, tri G x y z → p (gap x y z) = i ∨ p (gap x y z) = j

def visible (G : Graph V) (p : Slot V → L) (i : L) :=
  ∃ x y z, tri G x y z ∧ p (gap x y z) = i

theorem unique (m : net G) (h : field G R p) (k : avoids G p)
    (t : tri G x y z) (e : p (vertex x) = p (vertex y)) :
    ¬visible G p (p (vertex x)) := by
  rintro ⟨a,b,c,n,u⟩
  obtain ⟨i,j,r⟩ := k a b c n
  have d := (same_page m h t n).count_eq (p (gap a b c))
  simp only [page,List.count_cons,List.count_nil,beq_iff_eq,u,e] at d
  rw [u,e] at i j r
  split at d <;> grind only

theorem short (m : net G) (h : field G R p) (k : avoids G p)
    (t : tri G x y z) (e : p (vertex x) = p (vertex y)) : scarce G p := by
  refine ⟨p (vertex z),p (gap x y z),fun a b c n => ?_⟩
  have w := on_page m h t (show present G (gap a b c) from
    ⟨a,b,c,n,.inr (.inr (.inr rfl))⟩)
  have l : p (gap a b c) ≠ p (vertex x) := fun j => unique m h k t e ⟨a,b,c,n,j⟩
  simp [page,← e,l] at w
  exact w

theorem rich (m : net G) (h : field G R p) (k : avoids G p) (r : ¬scarce G p) :
    faithful G R p := by
  refine ⟨h,fun x y z t => ?_⟩
  have ne : ∀ a b c, tri G a b c → p (vertex a) ≠ p (vertex b) :=
    fun _ _ _ n e => r (short m h k n e)
  obtain ⟨i,j,u⟩ := k _ _ _ t
  simp [page,ne _ _ _ t,ne _ _ _ t.roll,(ne _ _ _ t.roll.roll).symm,i,j,u]

end Xinghan.Joint.Reading
