import FourteenAreaSum

/-! 一对共享顶点的相邻面必须给出严格负量。两面第三点不同，交会边确在两张读数中都改变。 -/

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

theorem negative (u : total D W < 0) : ∃ x y, (x,y) ∈ D ∧ W x y < 0 := by
  apply Classical.byContradiction
  intro n
  have t : 0 ≤ total D W := nonneg fun i j e =>
    Int.le_of_not_gt (fun k => n ⟨i,j,e,k⟩)
  omega

theorem pair_witness (m : Completion.scene G s v Y fs)
    (e : chart (cut G v) Y o p q F H₁) :
    ∃ x y z w, CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ z ≠ w ∧
      diagonal p q x y ∧ twice p q x y z + twice p q y x w < 0 := by
  obtain ⟨D,u⟩ := m.shortest.1.2
  have h := exact_net m e u
  obtain ⟨x,y,t,k⟩ := negative (D := D) (W := paired fs p q) (by omega)
  have a : (x,y) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ t))
  have b : (y,x) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,t,rfl⟩))
  obtain ⟨z,f⟩ := side_hit a
  obtain ⟨w,g⟩ := side_hit b
  rw [paired,bill_face m f,bill_face m g] at k
  have l : diagonal p q x y := by
    apply Classical.byContradiction
    intro r
    have s : ¬diagonal p q y x := fun h => r (diag_symm h)
    simp [r,s] at k
  rw [ite_eq_left l,ite_eq_left (diag_symm l)] at k
  refine ⟨x,y,z,w,f,g,?_,l,k⟩
  intro r
  subst w
  unfold twice wedge at k
  omega

theorem area_at (h : p z = p x ∨ p z = p y)
    (t : q z = q x ∨ q z = q y) :
    twice p q x y z = 0 ∨
    twice p q x y z = (p y - p x)*(q y - q x) ∨
    twice p q x y z = -((p y - p x)*(q y - q x)) := by
  rw [formula]
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] <;> simp

theorem unit_steps (a : binary p) (b : binary q) (e : diagonal p q x y) :
    signed ((p y - p x)*(q y - q x)) := by
  have u (r : V → Int) (t : binary r) (h : r x ≠ r y) : signed (r y - r x) := by
    have := t x
    have := t y
    unfold signed
    omega
  rcases u p a e.1 with i|i <;> rw [i] <;> have h := u q b e.2 <;> unfold signed at * <;> omega

end Xinghan.Joint.Area
