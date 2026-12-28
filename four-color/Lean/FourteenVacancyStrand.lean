import FourteenReadingResult

/-! 只准面报告一个符号。相等沿对点传播，改变向对面第三点发出指定。 -/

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

def plain (G : Graph V) (F : V → V → V → L) :=
  ∀ x y z, tri G x y z → F x y z = F y x z ∧ F x y z = F y z x

inductive strand (G : Graph V) (F : V → V → V → L) : V → V → Prop where
  | refl (x : V) : strand G F x x
  | symm {x y : V} : strand G F x y → strand G F y x
  | trans {x y z : V} : strand G F x y → strand G F y z → strand G F x z
  | step {a b x y : V} : tri G a b x → tri G a b y →
      F a b x = F a b y → strand G F x y

def wants (G : Graph V) (F : V → V → V → L) (x : V) (α : L) :=
  ∃ a b z w, strand G F x z ∧ tri G a b z ∧ tri G a b w ∧ F a b z ≠ F a b w ∧ α = F a b w

def consistent (G : Graph V) (F : V → V → V → L) :=
  ∀ x i j, wants G F x i → wants G F x j → i = j

def avoids_own (G : Graph V) (F : V → V → V → L) :=
  ∀ x y z, tri G x y z → ¬wants G F x (F x y z)

def free (G : Graph V) (F : V → V → V → L) (x : V) := ¬∃ i, wants G F x i

def untied (G : Graph V) (F : V → V → V → L) (x y : V) :=
  free G F x → ¬strand G F x y

def root (G : Graph V) (F : V → V → V → L) :=
  ∃ x y z, tri G x y z ∧ untied G F x y ∧ untied G F y z ∧ untied G F z x

theorem wants.move (h : wants G F y α) (t : strand G F x y) : wants G F x α := by
  obtain ⟨a,b,z,w,j,k,l,r,u⟩ := h
  exact ⟨a,b,z,w,t.trans j,k,l,r,u⟩

theorem request (t : tri G x y z) (n : tri G x y w) (e : F x y z ≠ F x y w) :
    wants G F z (F x y w) :=
  ⟨x,y,z,w,.refl _,t,n,e,rfl⟩

theorem source (h : wants G F x α) : ∃ a b c, tri G a b c ∧ F a b c = α := by
  obtain ⟨a,b,_,w,_,_,n,_,rfl⟩ := h
  exact ⟨a,b,w,n,rfl⟩

end Xinghan.Joint.Vacancy
