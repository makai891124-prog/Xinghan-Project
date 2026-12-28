import FourteenVacancyStrand

/-! 已被指定的顶点读所要的值，其余顶点暂用整条等价类作名字。 -/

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

noncomputable def tag (G : Graph V) (F : V → V → V → L) (x : V) : Sum L (V → Prop) :=
  if h : ∃ α, wants G F x α then .inl (Classical.choose h) else .inr (strand G F x)

noncomputable def read (G : Graph V) (F : V → V → V → L) : Slot V → Sum L (V → Prop)
  | .inl x => tag G F x
  | .inr (x,y,z) => .inl (F x y z)

def changed (G : Graph V) (F : V → V → V → L) (x y : V) :=
  tag G F x ≠ tag G F y

theorem prescribed (h : consistent G F) : tag G F x = .inl α ↔ wants G F x α := by
  unfold tag
  split
  · rename_i u
    have j := Classical.choose_spec u
    rw [Sum.inl.injEq]
    exact ⟨fun e => e ▸ j,fun k => h _ _ _ j k⟩
  rename_i u
  exact ⟨fun e => by contradiction,fun k => False.elim (u ⟨_,k⟩)⟩

theorem blank (h : free G F x) : tag G F x = .inr (strand G F x) :=
  dite_eq_right h

theorem parallel (h : consistent G F) (e : strand G F x y) : tag G F x = tag G F y := by
  by_cases u : ∃ i, wants G F x i
  · obtain ⟨i,j⟩ := u
    rw [(prescribed h).mpr j,(prescribed h).mpr (j.move e.symm)]
  have k : free G F y := fun ⟨i,n⟩ => u ⟨i,n.move e⟩
  rw [blank u,blank k]
  exact congrArg Sum.inr (funext fun _ => propext
    ⟨fun g => e.symm.trans g,fun g => e.trans g⟩)

theorem switch (h : consistent G F) (t : tri G x y z) (n : tri G x y w) :
    changed G F z w ↔ F x y z ≠ F x y w := by
  refine ⟨fun k b => k (parallel h (.step t n b)),fun e => ?_⟩
  unfold changed
  rw [(prescribed h).mpr (request t n e),(prescribed h).mpr (request n t e.symm)]
  exact fun k => e (Sum.inl.inj k.symm)

end Xinghan.Joint.Vacancy
