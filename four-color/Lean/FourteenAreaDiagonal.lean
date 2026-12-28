import FourteenAreaNet

/-! 把三角面的有向面积记在两个二值读数都改变的边上。退化面的贡献为零。 -/

namespace Xinghan.Joint.Area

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis
variable {H₁ : V → V → Prop}

def diagonal (p q : V → Int) (x y : V) := p x ≠ p y ∧ q x ≠ q y

theorem diag_symm (t : diagonal p q x y) : diagonal p q y x := ⟨t.1.symm,t.2.symm⟩

theorem either_bit (a : binary p) (x y z : V) (h : p x ≠ p y) :
    p z = p x ∨ p z = p y := by
  have i := a x
  have j := a y
  have k := a z
  omega

theorem repeated (h : p x = p y) (k : q x = q y) (z : V) : twice p q x y z = 0 := by
  rw [formula,h,k]
  simp

theorem unique_diag (a : binary p) (b : binary q)
    (n : twice p q x y z ≠ 0) (e : diagonal p q x y) : ¬diagonal p q y z := by
  intro d
  have u := (either_bit a x y z e.1).resolve_right d.1.symm
  have t := (either_bit b x y z e.2).resolve_right d.2.symm
  rw [rotated,rotated,repeated u t] at n
  exact n rfl

theorem has_diag (n : twice p q x y z ≠ 0) :
    diagonal p q x y ∨ diagonal p q y z ∨ diagonal p q z x := by
  have i : ¬(p x = p y ∧ q x = q y) := fun t => n (repeated t.1 t.2 _)
  have j : ¬(p y = p z ∧ q y = q z) := fun t => n ((rotated _ _ _ _ _).trans
    (repeated t.1 t.2 _))
  have k : ¬(p z = p x ∧ q z = q x) := fun t => n ((rotated _ _ _ _ _).trans
    ((rotated _ _ _ _ _).trans (repeated t.1 t.2 _)))
  have u : ¬(p x = p y ∧ p y = p z) := by
    rintro ⟨u,w⟩
    apply n
    rw [formula,u,w]
    simp
  have v : ¬(q x = q y ∧ q y = q z) := by
    rintro ⟨u,w⟩
    apply n
    rw [formula,u,w]
    simp
  unfold diagonal
  grind only

noncomputable def bill (fs : List (Face V)) (p q : V → Int) (x y : V) :=
  if diagonal p q x y then
    if h : ∃ z, CyclicFace fs x y z then twice p q x y h.choose else 0
  else 0

theorem bill_face (m : Completion.scene G s v Y fs) (t : CyclicFace fs x y z) (p q : V → Int) :
    bill fs p q x y = if diagonal p q x y then twice p q x y z else 0 := by
  have h : ∃ k, CyclicFace fs x y k := ⟨_,t⟩
  have e := Core.one_third m.wheel m.shortest (rotate (rotate h.choose_spec)) (rotate (rotate t))
  unfold bill
  simp only [h,↓reduceDIte,e]

end Xinghan.Joint.Area
