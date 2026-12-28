import FourteenWiringResult

/-! 四项分离后，其余任何相容标价都能由它逐项读出。 -/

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

def faithful (G : Graph V) (R : V → V → Prop) (p : Slot V → L) :=
  field G R p ∧ ∀ x y z, tri G x y z → (page p x y z).Nodup

theorem bring (m : net G) (R : V → V → Prop) (t : tri G x y z) (e : present G i₁) :
    ∃ j, here x y z j ∧ joined G R i₁ j := by
  have h := on_page m (canonical G R) t e
  simp only [page,List.mem_cons,List.not_mem_nil,or_false,Wiring.together] at h
  rcases h with h|h|h|h
  · exact ⟨_,.inl rfl,h⟩
  · exact ⟨_,.inr (.inl rfl),h⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),h⟩
  exact ⟨_,.inr (.inr (.inr rfl)),h⟩

theorem compare (m : net G) (h : field G R p) {r : Slot V → M} (k : field G R r)
    (t : tri G x y z) (f : L → M) (e : ∀ i, here x y z i → f (p i) = r i)
    (u : present G i₁) : f (p i₁) = r i₁ := by
  obtain ⟨j,a,n⟩ := bring m R t u
  rw [h n,k n,e j a]

theorem factor (m : net G) (h : faithful G R p) {r : Slot V → M} (k : field G R r) :
    ∃ f : L → M, ∀ i, present G i → f (p i) = r i := by
  obtain ⟨x,y,z,t⟩ := m.start
  let f (a : L) :=
    if a = p (vertex x) then r (vertex x) else
    if a = p (vertex y) then r (vertex y) else
    if a = p (vertex z) then r (vertex z) else r (gap x y z)
  have u := h.2 _ _ _ t
  simp [page] at u
  have j : ∀ i, here x y z i → f (p i) = r i := by
    rintro _ (rfl|rfl|rfl|rfl) <;> unfold f <;> grind only
  exact ⟨f,fun _ n => compare m h.1 k t f j n⟩

theorem equality (m : net G) (h : faithful G R p)
    (e : present G i₁) (k : present G i₂) : p i₁ = p i₂ ↔ joined G R i₁ i₂ := by
  refine ⟨fun b => ?_,fun t => h.1 t⟩
  obtain ⟨f,l⟩ := factor m h (canonical G R)
  exact Wiring.together.mp ((l _ e).symm.trans ((congrArg f b).trans (l _ k)))

theorem of_apart (m : net G) (a : apart G R) : faithful G R (cluster G R) := by
  obtain ⟨x,y,z,t,h⟩ := a
  exact ⟨canonical G R,fun _ _ _ n => (same_page m (canonical G R) t n).nodup h⟩

end Xinghan.Joint.Reading
