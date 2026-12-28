import FourteenPinsTotal

/-! 每张面连同三个点的应答，都是初始四项的一个排列。 -/

namespace Xinghan.Joint.Pins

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
open Xinghan.Joint.Vacancy (strand wants tag plain consistent represents)
variable {K : V → V → V → M} {γ δ : L}
variable {J : V → L → Prop}

noncomputable def table (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) :
    Slot V → L
  | .inl x => answer G F J x
  | .inr (x,y,z) => F x y z

theorem applies (h : single G F J) : consistent G F :=
  fun _ _ _ i j => h _ _ _ (.inl i) (.inl j)

theorem agree (m : net G) (p : anchored G F J) (h : single G F J)
    (t : tri G x y z) (n : tri G x y w) (k : ¬Vacancy.changed G F z w) :
    answer G F J z = answer G F J w := by
  have i : F x y z = F x y w :=
    Classical.byContradiction fun b => k ((Vacancy.switch (applies h) t n).mpr b)
  obtain ⟨α,u⟩ := total m p (show active G z from ⟨x,t.2.2⟩)
  rw [correct h u,correct h (u.move (.step n t i.symm))]

theorem wired (m : net G) (p : anchored G F J) (r : plain G F) (h : single G F J) :
    field G (Vacancy.changed G F) (table G F J) := by
  intro a b k
  have c := applies h
  induction k with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | swap t => exact (r _ _ _ t).1
  | roll t => exact (r _ _ _ t).2
  | direct t n k => exact agree m p h t n k
  | equal t n k =>
    exact Classical.byContradiction (fun e => k ((Vacancy.switch c t n).mpr e))
  | cross t n k => exact correct h (.inl (Vacancy.request t n ((Vacancy.switch c t n).mp k)))
  | back t n k => exact (correct h (.inl
      (Vacancy.request n t ((Vacancy.switch c t n).mp k).symm))).symm

theorem precise (m : net G) (p : anchored G F J) (r : plain G F) (h : single G F J) :
    faithful G (Vacancy.changed G F) (table G F J) := by
  have u := wired m p r h
  obtain ⟨x,y,z,i,j,k,t,e,f,n,g⟩ := p
  refine ⟨u,fun _ _ _ w => (same_page m u t w).nodup ?_⟩
  change [answer G F J x,answer G F J y,answer G F J z,F x y z].Nodup
  rw [correct h (init e),correct h (init f),correct h (init n)]
  exact g

end Xinghan.Joint.Pins
