import FourteenFaceCutsOther

/-! 面内三角相加，区域内每条共用边的两份读数反向抵消，边界留下一个单位容量。 -/

namespace Xinghan.Joint.FaceCuts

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}

theorem same_hit (a : region fs A) (f : CyclicFace fs x y z) : hit A x y = hit A y z := by
  have h := a _ _ _ f
  simp only [hit,h]

theorem sum_faces (a : region fs A) (W : V → V → Int) (t : ts ⊆ fs) :
    mass ts (row W) A = total (ts.flatMap sides) (readOn A W) := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have u := ih (fun _ h => t (List.mem_cons_of_mem _ h))
    have k : CyclicFace fs x y z := .inl (t List.mem_cons_self)
    have l : row (readOn A W) (x,y,z) = hit A x y * row W (x,y,z) := by
      rw [row_at,row_at]
      unfold readOn
      rw [same_hit a k,same_hit a (rotate k)]
      grind only
    rw [mass_cons,List.flatMap_cons,total_append,u]
    exact congrArg (· + total (ts.flatMap sides) (readOn A W)) l.symm

theorem read_eq (A : V → V → Prop)
    (h : ∀ x y, (x,y) ∈ D → W x y = U x y) : total D (readOn A W) = total D (readOn A U) := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ t
  simp only [readOn,h _ _ t]

theorem pair (D : List (Edge V)) (A : V → V → Prop) (W : V → V → Int)
    (r : ∀ x y, (x,y) ∈ D → W y x = -W x y) :
    total D (readOn A W) + total (D.map Prod.swap) (readOn A W) = total D (send A W) := by
  rw [Area.reversed,← total_add]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ t
  simp only [readOn,send,sign,r _ _ t]
  grind only

theorem field (a : region fs A) (d : insideList Y fs D)
    (h : ∀ x y, (x,y) ∈ border Y → W x y = P x y)
    (r : ∀ x y, (x,y) ∈ D → W y x = -W x y) :
    request Y fs P (row W) A = total D (send A W) := by
  unfold request
  rw [sum_faces a W (List.Subset.refl _),Surgery.perm_total d,total_append,total_append,read_eq A h]
  have t := pair D A W r
  omega

end Xinghan.Joint.FaceCuts
