import FourteenWiringRules

/-! 沿任意相邻次序传递，每张三角形报告同一张带重数的四项表。 -/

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

def page (p : Slot V → L) (x y z : V) :=
  [p (vertex x),p (vertex y),p (vertex z),p (gap x y z)]

theorem exchange (h : field G R p) (t : tri G x y z) :
    (page p x y z).Perm (page p y x z) := by
  unfold page
  rw [h (.swap t)]
  exact .swap _ _ _

theorem rotate (h : field G R p) (t : tri G x y z) :
    (page p x y z).Perm (page p y z x) := by
  unfold page
  rw [h (.roll t)]
  exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))

theorem across (h : field G R p) (t : tri G x y z) (f : tri G x y w) :
    (page p x y z).Perm (page p x y w) := by
  unfold page
  by_cases k : R z w
  · rw [h (.cross t f k),h (.back t f k)]
    exact .cons _ (.cons _ (.swap _ _ _))
  rw [h (.direct t f k),h (.equal t f k)]

theorem same_page (m : net G) (h : field G R p) (t : tri G x y z) (n : tri G a b c) :
    (page p x y z).Perm (page p a b c) := by
  let P i j k := (page p x y z).Perm (page p i j k)
  have r : spread G P :=
    ⟨fun _ _ _ e u => List.Perm.trans u (exchange h e),
      fun _ _ _ e u => List.Perm.trans u (rotate h e),
      fun _ _ _ _ e f u => List.Perm.trans u (across h e f)⟩
  exact m.linked P r _ _ _ t (List.Perm.refl _) _ _ _ n

theorem on_page (m : net G) (h : field G R p) (t : tri G x y z) (a : present G i₁) :
    p i₁ ∈ page p x y z := by
  obtain ⟨u,w,j,n,q⟩ := a
  apply (same_page m h n t).mem_iff.mp
  rcases q with rfl|rfl|rfl|rfl <;> simp [page]

theorem ceiling (m : net G) (h : field G R p) {l : List L} (n : l.Nodup)
    (e : ∀ a ∈ l, ∃ b, present G b ∧ p b = a) : l.length ≤ 4 := by
  obtain ⟨x,y,z,t⟩ := m.start
  have u : l ⊆ page p x y z := by
    intro i j
    obtain ⟨b,k,rfl⟩ := e i j
    exact on_page m h t k
  exact n.length_le_of_subset u

end Xinghan.Joint.Wiring
