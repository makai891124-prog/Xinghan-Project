import FourteenBinaryRowsBasic

/-! 跨边成对时两侧改变同时出现。其余边已固定为一。闭合面集的模二行和等于面数的奇偶。 -/

namespace Xinghan.Joint.BinaryRows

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
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}

theorem trim (p : shut μ ((x,y)::D)) (u : μ x = μ y) : shut μ D := by
  intro a b e n
  have h := p a b (List.mem_cons_of_mem _ e) n
  simp only [List.mem_cons,Prod.mk.injEq] at h
  grind only

theorem trim_two (p : shut μ ((x,y)::(y,x)::D)) (nd : ((x,y)::(y,x)::D).Nodup) : shut μ D := by
  intro a b e n
  have h := p a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)) n
  simp only [List.nodup_cons,List.mem_cons,Prod.mk.injEq] at h nd
  grind only

theorem parity_sum {D : List (Edge V)} (a : basic μ W) (w : shut μ D) (nd : D.Nodup) :
    total D W % 2 = (D.length : Int) % 2 := by
  match D with
  | [] => rfl
  | (x,y) :: ds =>
    by_cases i : μ x = μ y
    · have j := parity_sum a (trim w i) (List.nodup_cons.mp nd).2
      rw [total_cons,a.2 x y i,List.length_cons]
      omega
    have k : (y,x) ∈ ds := by
      have r := w _ _ List.mem_cons_self i
      simp only [List.mem_cons,Prod.mk.injEq] at r
      grind only
    have u := (List.perm_cons_erase k).cons (x,y)
    have t : shut μ ((x,y)::(y,x)::ds.erase (y,x)) :=
      fun b c d e => u.mem_iff.mp (w b c (u.mem_iff.mpr d) e)
    have h := u.nodup_iff.mp nd
    have l : (ds.erase (y,x)).length < ((x,y)::ds).length := by
      rw [List.length_erase_of_mem k,List.length_cons]
      omega
    have q := parity_sum a (trim_two t h) (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
    rw [Surgery.perm_total u,total_cons,total_cons,a.1 _ _,u.length_eq,List.length_cons,List.length_cons]
    omega
termination_by D.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

theorem required (a : feasible μ fs) : check μ fs := by
  obtain ⟨W,b,k⟩ := a
  intro ts sub nd h
  have p := parity_sum b h nd
  have r := sum_of (ts := ts) (W := W) (fun _ t => k _ (sub t))
  rw [triple] at p
  omega

end Xinghan.Joint.BinaryRows
