import FourteenPinsConflict

/-! 无论指定之间是否已经冲突，每个参与三角形的点都能从某个来源获得指定。 -/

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

def active (G : Graph V) (x : V) := ∃ y, G.edge x y

def heard (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) (x : V) :=
  ∃ i, writes G F J x i

theorem next (t : tri G x y z) (n : tri G x y w) (h : heard G F J z) :
    heard G F J w := by
  by_cases k : F x y w = F x y z
  · obtain ⟨i,h⟩ := h
    exact ⟨i,h.move (.step n t k)⟩
  exact ⟨_,.inl (Vacancy.request n t k)⟩

theorem total (m : net G) (p : anchored G F J) (u : active G x) : heard G F J x := by
  let H := heard G F J
  let P a b c := H a ∧ H b ∧ H c
  have r : spread G P :=
    ⟨fun _ _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩,fun _ _ _ _ h => ⟨h.2.1,h.2.2,h.1⟩,
      fun _ _ _ _ t n h => ⟨h.1,h.2.1,next t n h.2.2⟩⟩
  obtain ⟨a,b,c,i,j,k,t,q,l,h,_⟩ := p
  obtain ⟨w,e⟩ := u
  obtain ⟨z,f⟩ := m.cover _ _ e
  exact (m.linked P r _ _ _ t ⟨⟨i,init q⟩,⟨j,init l⟩,⟨k,init h⟩⟩ _ _ _ f).1

noncomputable def answer (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) (x : V) : L :=
  if h : heard G F J x then Classical.choose h else F x x x

theorem correct (h : single G F J) (s : writes G F J x α) : answer G F J x = α := by
  have t : heard G F J x := ⟨α,s⟩
  rw [answer,dite_eq_left t]
  exact h _ _ _ (Classical.choose_spec t) s

theorem read_all (m : net G) (p : anchored G F J) (h : single G F J)
    (e : active G x) : answer G F J x = α ↔ writes G F J x α := by
  refine ⟨fun k => ?_,correct h⟩
  obtain ⟨i,r⟩ := total m p e
  rw [← k,correct h r]
  exact r

end Xinghan.Joint.Pins
