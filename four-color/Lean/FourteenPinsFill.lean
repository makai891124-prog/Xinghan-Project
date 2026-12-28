import FourteenPinsTable

/-! 任意给定的报告和初始指定，恰在没有冲突路径时能保持每一页的重数。 -/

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

def fills (G : Graph V) (F : V → V → V → L) (J : V → L → Prop) (u : V → L) :=
  (∀ x i, J x i → u x = i) ∧
  ∀ x y z a b c, tri G x y z → tri G a b c →
    [u x,u y,u z,F x y z].Perm [u a,u b,u c,F a b c]

variable {l₁ l₂ : V → L}

theorem pair (t : [α,β].Perm [γ,δ]) :
    (α = γ ∧ β = δ) ∨ (α = δ ∧ β = γ) := by
  have a := t.mem_iff (a:=α)
  have b := t.mem_iff (a:=β)
  have c := t.mem_iff (a:=γ)
  have d := t.mem_iff (a:=δ)
  simp at a b c d
  grind only

theorem sides (h : fills G F J l₁) (t : tri G x y z) (n : tri G x y w) :
    (l₁ z = l₁ w ∧ F x y z = F x y w) ∨ (l₁ z = F x y w ∧ F x y z = l₁ w) :=
  pair (h.2 _ _ _ _ _ _ t n).cons_inv.cons_inv

theorem constant (h : fills G F J l₁) (s : strand G F x y) : l₁ x = l₁ y := by
  induction s with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | step t n k =>
    have r := sides h t n
    grind only

theorem obey (h : fills G F J l₁) (w : writes G F J x α) : l₁ x = α := by
  obtain ⟨z,(k|⟨a,b,w,t,n,p,rfl⟩),s⟩ := source.mp w
  · exact (constant h s).trans (h.1 _ _ k)
  exact (constant h s).trans ((sides h t n).resolve_left (fun r => p r.2)).1

theorem only (m : net G) (p : anchored G F J) (h : fills G F J l₁)
    (k : fills G F J l₂) (e : active G x) :
    l₁ x = l₂ x := by
  obtain ⟨i,s⟩ := total m p e
  exact (obey h s).trans (obey k s).symm

theorem exact (m : net G) (p : anchored G F J) (r : plain G F) :
    ¬conflict G F J ↔ ∃ u, fills G F J u := by
  rw [← unique]
  constructor
  · intro h
    exact ⟨answer G F J,fun _ _ k => correct h (init k),
      fun _ _ _ _ _ _ t n => same_page m (wired m p r h) t n⟩
  rintro ⟨_,a⟩ _ _ _ i j
  exact (obey a i).symm.trans (obey a j)

end Xinghan.Joint.Pins
