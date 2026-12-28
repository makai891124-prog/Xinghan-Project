import FourteenWiringPage

/-! 把第一张表临时命名成四个码。其余三角形沿用这个命名。 -/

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

def apart (G : Graph V) (R : V → V → Prop) :=
  ∃ x y z, tri G x y z ∧ (page (cluster G R) x y z).Nodup

def realizes (G : Graph V) (R : V → V → Prop) (g : V → Color) :=
  Proper G.edge g ∧ ∀ x y z w, tri G x y z → tri G x y w → (R z w ↔ g z ≠ g w)

theorem label_four (a b c d : L) (h : [a,b,c,d].Nodup) :
    ∃ f : L → Color, f a = (false,false) ∧ f b = (false,true) ∧
      f c = (true,false) ∧ f d = (true,true) := by
  let f (i : L) : Color :=
    if i = a then (false,false) else if i = b then (false,true)
      else if i = c then (true,false) else (true,true)
  simp only [List.nodup_cons,List.mem_cons] at h
  refine ⟨f,?_⟩
  unfold f
  grind only

theorem separate (m : net G) (h : field G R p) (t : tri G x y z)
    (k : (page p x y z).Nodup) :
    ∃ q : Slot V → Color, field G R q ∧ ∀ a b c, tri G a b c → (page q a b c).Nodup := by
  unfold page at k
  obtain ⟨f,r,s,i,j⟩ := label_four _ _ _ _ k
  have e := h.map f
  refine ⟨_,e,fun _ _ _ n => (same_page m e t n).nodup ?_⟩
  simp [page,r,s,i,j]

theorem restore (h : field G R p) (n : ∀ a b c, tri G a b c → (page p a b c).Nodup)
    (t : tri G x y z) (f : tri G x y w) :
    R z w ↔ p (vertex z) ≠ p (vertex w) := by
  constructor
  · intro k
    have a := n _ _ _ f
    simp only [page,List.nodup_cons,List.mem_singleton] at a
    rw [h (.cross t f k)]
    exact Ne.symm a.2.2.1
  exact fun e => Classical.byContradiction fun k => e (h (.direct t f k))

theorem decode (m : net G) (h : apart G R) : ∃ g, realizes G R g := by
  obtain ⟨x,y,z,t,k⟩ := h
  obtain ⟨q,r,d⟩ := separate m (canonical G R) t k
  refine ⟨q ∘ vertex,?_,fun _ _ _ _ n f => restore r d n f⟩
  intro a b e
  obtain ⟨c,f⟩ := m.cover _ _ e
  exact fun k => (List.nodup_cons.mp (d _ _ _ f)).1 (List.mem_cons.mpr (.inl k))

end Xinghan.Joint.Wiring
