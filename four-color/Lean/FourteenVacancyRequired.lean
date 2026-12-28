import FourteenVacancySufficient

/-! 反向核查从实际着色发出的每一份指定，直接推出三项必要条件。 -/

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

def unequal (g : V → Color) := fun a b => g a ≠ g b

theorem by_color (a : Proper G.edge g) : realizes G (unequal g) g :=
  ⟨a,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem unchanged (a : represents G F g) : plain G F := by
  have h := emitted (by_color a.1)
  intro x y z t
  exact ⟨(a.2 _ _ _ _ _ _ t t.swap).mpr (h (.swap t)),
    (a.2 _ _ _ _ _ _ t t.roll).mpr (h (.roll t))⟩

theorem same (a : represents G F g) (t : tri G x y z) (n : tri G x y w) :
    F x y z = F x y w ↔ g z = g w := by
  have h := emitted (by_color a.1)
  rw [a.2 _ _ _ _ _ _ t n]
  constructor
  · intro e
    by_cases k : g z = g w
    · exact k
    have r := h (.cross t n k)
    rw [← e] at r
    exact False.elim ((omits (g x) (g y) (g z)).2.2 r.symm)
  exact fun e => h (.equal t n (fun b => b e))

theorem uniform (a : represents G F g) (s : strand G F x y) : g x = g y := by
  induction s with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | step t n k => exact (same a t n).mp k

theorem receive (a : represents G F g) (s : wants G F x α) :
    ∃ i j k, tri G i j k ∧ α = F i j k ∧ g x = record g (gap i j k) := by
  obtain ⟨i,j,z,w,u,t,n,b,rfl⟩ := s
  exact ⟨_,_,_,n,rfl,(uniform a u).trans (emitted (by_color a.1)
    (.cross t n (fun e => b ((same a t n).mpr e))))⟩

theorem required (m : net G) (a : represents G F g) : valid G F := by
  have p : ∀ x y z, tri G x y z → untied G F x y :=
    fun _ _ _ t _ s => a.1 _ _ t.1 (uniform a s)
  obtain ⟨u,w,z,t⟩ := m.start
  refine ⟨unchanged a,?_,?_,u,w,z,t,p _ _ _ t,p _ _ _ t.roll,p _ _ _ t.roll.roll⟩
  · intro x i j r k
    obtain ⟨b,c,d,n,rfl,q⟩ := receive a r
    obtain ⟨e,f,l,v,rfl,h⟩ := receive a k
    exact (a.2 _ _ _ _ _ _ n v).mpr (q.symm.trans h)
  intro x y z n r
  obtain ⟨b,c,d,h,i,j⟩ := receive a r
  rw [← (a.2 _ _ _ _ _ _ n h).mp i] at j
  exact (omits (g x) (g y) (g z)).1 j.symm

end Xinghan.Joint.Vacancy
