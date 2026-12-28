import FourteenBinaryRowsEdit

/-! 二元方程组的相容性。若当前各行没有暴露的跨边，最后一行由闭合面集的偶性强迫。 -/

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

theorem conclude (a : feasible μ ts) (u : shut μ ((f::ts).flatMap sides))
    (nd : ((f::ts).flatMap sides).Nodup) (p : (f::ts).length % 2 = 0) :
    feasible μ (f::ts) := by
  obtain ⟨W,b,t⟩ := a
  have h := parity_sum b u nd
  rw [triple,List.flatMap_cons,total_append] at h
  have i := sum_of t
  have l : row W f % 2 = 0 := by unfold row; omega
  exact ⟨_,b,fun r s => (List.mem_cons.mp s).elim (fun k => k ▸ l) (t r)⟩

theorem induction_step (k : check μ fs) (r : ts ⊆ fs) (nd : (ts.flatMap sides).Nodup)
    (ih : ∀ u : List (Face V), u.length < ts.length → u ⊆ fs →
      (u.flatMap sides).Nodup → feasible μ u) : feasible μ ts := by
  by_cases closed : shut μ (ts.flatMap sides)
  · cases ts with
    | nil => exact ⟨fun _ _ => 1,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,fun _ h => (List.not_mem_nil h).elim⟩
    | cons f s =>
      have a := nd
      rw [List.flatMap_cons] at a
      have l := ih s (by simp) (fun _ e => r (List.mem_cons_of_mem _ e)) (List.nodup_append.mp a).2.1
      exact conclude l closed nd (k _ r nd closed)
  unfold shut at closed
  simp only [Classical.not_forall] at closed
  obtain ⟨x,y,e,b,h⟩ := closed
  obtain ⟨f,w,p⟩ := List.mem_flatMap.mp e
  have u := List.perm_cons_erase w
  have d := List.Perm.flatMap_right sides u
  have t := d.nodup_iff.mp nd
  have q := t
  rw [List.flatMap_cons] at q
  have j := ih (ts.erase f) (by have := u.length_eq; simp only [List.length_cons] at this; omega)
    (fun _ g => r (u.mem_iff.mpr (List.mem_cons_of_mem _ g))) (List.nodup_append.mp q).2.1
  obtain ⟨W,a,z⟩ := patch p (fun v => h (d.mem_iff.mpr v)) b t j
  exact ⟨W,a,fun _ v => z _ (u.mem_iff.mp v)⟩

theorem extension (d : (fs.flatMap sides).Nodup) : feasible μ fs ↔ check μ fs := by
  refine ⟨required,fun h => ?_⟩
  have t (n : Nat) (l : List (Face V)) (e : l.length = n) (r : l ⊆ fs)
      (w : (l.flatMap sides).Nodup) : feasible μ l := by
    induction n using Nat.strongRecOn generalizing l with
    | ind n ih => exact induction_step h r w (fun q k => ih _ (by omega) q rfl)
  exact t _ fs rfl (fun _ v => v) d

end Xinghan.Joint.BinaryRows
