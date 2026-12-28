import FourteenPinsFill

/-! 以自然数作无上界的名字。只在起始三角形作一次校准。 -/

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

def pins (x y z i : V) (n : Nat) :=
  (i = x ∧ n = 0) ∨ (i = y ∧ n = 1) ∨ (i = z ∧ n = 2)

def test (G : Graph V) (x y z : V) (F : V → V → V → Nat) :=
  plain G F ∧ F x y z = 3 ∧ ¬conflict G F (pins x y z)

variable {B : V → V → V → Nat}

theorem start (t : tri G x y z) (e : test G x y z B) : anchored G B (pins x y z) :=
  ⟨x,y,z,0,1,2,t,.inl ⟨rfl,rfl⟩,.inr (.inl ⟨rfl,rfl⟩),
    .inr (.inr ⟨rfl,rfl⟩),by rw [e.2.1]; simp⟩

theorem law (m : net G) (t : tri G x y z) (e : test G x y z B) (n : tri G a b c) :
    let u := answer G B (pins x y z)
    [u a,u b,u c,B a b c].Perm [0,1,2,3] := by
  have h := unique.mpr e.2.2
  have u := same_page m (wired m (start t e) e.1 h) n t
  have i : writes G B (pins x y z) x 0 := init (.inl ⟨rfl,rfl⟩)
  have j : writes G B (pins x y z) y 1 := init (.inr (.inl ⟨rfl,rfl⟩))
  have k : writes G B (pins x y z) z 2 := init (.inr (.inr ⟨rfl,rfl⟩))
  simp only [page,vertex,gap,table,correct h i,correct h j,correct h k,e.2.1] at u
  exact u

theorem bound (m : net G) (t : tri G x y z) (e : test G x y z B) (n : tri G a b c) :
    B a b c < 4 := by
  have i : B a b c ∈ [0,1,2,3] := (law m t e n).mem_iff.mp (by simp)
  simp at i
  omega

noncomputable def number (a b c i : Color) : Nat :=
  if i = a then 0 else if i = b then 1 else if i = c then 2 else 3

theorem labels {a b c d : Color} (e : [a,b,c,d].Nodup) :
    let f := number a b c
    f a = 0 ∧ f b = 1 ∧ f c = 2 ∧ f d = 3 := by
  simp [number] at e ⊢
  grind only

end Xinghan.Joint.Pins
