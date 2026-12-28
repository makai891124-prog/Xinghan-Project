import FourteenFourReportsEnough

/-! 三点作一次初始校准。两份不同的指定若能沿相等对边相遇，就得到一个可直接复查的冲突。 -/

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

def writes (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) (x : V) (α : L) :=
  wants G F x α ∨ ∃ a, J a α ∧ strand G F x a

def single (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) :=
  ∀ x i j, writes G F J x i → writes G F J x j → i = j

def given (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) (x : V) (α : L) :=
  J x α ∨ ∃ a b w, tri G a b x ∧ tri G a b w ∧ F a b x ≠ F a b w ∧ α = F a b w

def conflict (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) :=
  ∃ x y i j, given G F J x i ∧ given G F J y j ∧ i ≠ j ∧ strand G F x y

theorem source : writes G F J x α ↔ ∃ y, given G F J y α ∧ strand G F x y := by
  constructor
  · rintro (⟨a,b,z,w,u,t,n,p,q⟩|⟨y,k,r⟩)
    · exact ⟨z,.inr ⟨a,b,w,t,n,p,q⟩,u⟩
    exact ⟨y,.inl k,r⟩
  rintro ⟨y,(k|⟨a,b,w,t,n,p,q⟩),u⟩
  · exact .inr ⟨y,k,u⟩
  exact .inl ⟨a,b,y,w,u,t,n,p,q⟩

theorem unique : single G F J ↔ ¬conflict G F J := by
  constructor
  · rintro h ⟨x,y,i,j,t,u,e,p⟩
    exact e (h x _ _ (source.mpr ⟨x,t,.refl _⟩) (source.mpr ⟨y,u,p⟩))
  intro h x i j t u
  obtain ⟨a,k,n⟩ := source.mp t
  obtain ⟨b,m,q⟩ := source.mp u
  exact Classical.byContradiction fun e => h ⟨a,b,i,j,k,m,e,n.symm.trans q⟩

theorem writes.move (u : writes G F J y α) (t : strand G F x y) :
    writes G F J x α := by
  obtain ⟨z,r,k⟩ := source.mp u
  exact source.mpr ⟨z,r,t.trans k⟩

theorem init (h : J x α) : writes G F J x α := .inr ⟨x,h,.refl _⟩

def anchored (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) :=
  ∃ x y z i j k, tri G x y z ∧ J x i ∧ J y j ∧ J z k ∧ [i,j,k,F x y z].Nodup

end Xinghan.Joint.Pins
