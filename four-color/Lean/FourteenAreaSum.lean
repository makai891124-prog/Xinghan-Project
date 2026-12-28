import FourteenAreaDiagonal

/-! 逐面相加再按无向内边配对。允许多个接触点和退化的三角面。 -/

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

theorem tri_bill (m : Completion.scene G s v Y fs) (a : binary p) (b : binary q)
    (t : CyclicFace fs x y z) :
    bill fs p q x y + bill fs p q y z + bill fs p q z x = twice p q x y z := by
  rw [bill_face m t,bill_face m (rotate t),bill_face m (rotate (rotate t))]
  have u := rotated p q x y z
  have w := rotated p q y z x
  by_cases n : twice p q x y z = 0
  · grind only
  have i := unique_diag a b n
  have j := unique_diag a b (show twice p q y z x ≠ 0 by omega)
  have k := unique_diag a b (show twice p q z x y ≠ 0 by omega)
  have h := has_diag n
  grind only

theorem collect (m : Completion.scene G s v Y fs) (a : binary p) (b : binary q)
    (u : ts ⊆ fs) : total (ts.flatMap sides) (bill fs p q) = add_faces ts (twice p q) := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have e := tri_bill m a b (show CyclicFace fs x y z from .inl (u List.mem_cons_self))
    rw [List.flatMap_cons,total_append,ih (fun _ t => u (List.mem_cons_of_mem _ t))]
    simp only [add_faces,List.map_cons,List.sum_cons,sides,total_cons]
    change _ + (_ + (_ + 0)) + _ = _
    omega

theorem on_rim (e : chart G Y o p q F H₁) (fs : List (Face V)) :
    total (border Y) (bill fs p q) = 0 := by
  obtain ⟨a,b,c,d,t⟩ := e.base
  obtain ⟨h,i,j,k,l⟩ := e.tall
  rw [at_border Y _ o]
  simp [bill,diagonal,back,atSeat,a,b,c,d,t,h,i,j,k,l]

theorem reversed (E : List (Edge V)) (W : V → V → Int) :
    total (E.map Prod.swap) W = total E (fun x y => W y x) := by
  simp [total,Function.comp_def]

noncomputable def paired (fs : List (Face V)) (p q : V → Int) (x y : V) :=
  bill fs p q x y + bill fs p q y x

theorem exact_net (m : Completion.scene G s v Y fs) (e : chart (cut G v) Y o p q F H₁)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    total D (paired fs p q) = -2 := by
  have r := collect (ts := fs) m e.xbit e.ybit (fun _ t => t)
  rw [Surgery.perm_total u,total_append,total_append,on_rim e,reversed,net m e] at r
  change total D (fun x y => bill fs p q x y + bill fs p q y x) = _
  rw [total_add]
  omega

end Xinghan.Joint.Area
