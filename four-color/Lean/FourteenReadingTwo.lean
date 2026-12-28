import FourteenReadingMany

/-! 若真正分离的面表只露出一两个空位值，它们可以合用一个名字。 -/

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

def straight (V : Type) := fun (_ _ : V) => False

noncomputable def fuse (i j a : L) := if a = i then j else a

theorem fused {i j a : L} (h : a = i ∨ a = j) : fuse i j a = j := by
  unfold fuse
  grind only

def attach (u : V → L) : Slot V → Option L
  | .inl x => some (u x)
  | .inr _ => none

theorem attach_field {u : V → L}
    (h : ∀ x y z w, tri G x y z → tri G x y w → u z = u w) :
    field G (straight V) (attach u) := by
  intro a b r
  induction r with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | swap | roll | equal => rfl
  | direct t f _ => exact congrArg some (h _ _ _ _ t f)
  | cross _ _ k | back _ _ k => exact False.elim k

theorem merge {i j : L} (h : faithful G R p)
    (k : ∀ x y z, tri G x y z → p (gap x y z) = i ∨ p (gap x y z) = j) :
    faithful G (straight V) (attach (fuse i j ∘ p ∘ vertex)) := by
  constructor
  · apply attach_field
    intro x y z w t f
    simp only [Function.comp_apply]
    by_cases r : R z w
    · rw [h.1 (.cross t f r),← h.1 (.back t f r),fused (k _ _ _ t),fused (k _ _ _ f)]
    rw [h.1 (.direct t f r)]
  intro x y z t
  have n := h.2 _ _ _ t
  have y₁ := k _ _ _ t
  simp [page] at n
  simp only [page,Function.comp_apply,attach,vertex,gap,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,Option.some.injEq,reduceCtorEq,List.nodup_nil]
  unfold fuse vertex at *
  grind only

theorem close (m : net G) (h : faithful G R p) (k : scarce G p) :
    apart G (straight V) := by
  obtain ⟨i,j,u⟩ := k
  have t := merge h u
  obtain ⟨x,y,z,n⟩ := m.start
  exact splits t.1 n (t.2 _ _ _ n)

end Xinghan.Joint.Reading
