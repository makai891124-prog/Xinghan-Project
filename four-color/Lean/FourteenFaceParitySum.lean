import FourteenFaceParityNecessary

/-! 从原表选出整组面。其余有向边上的测量为零，故选择前后总和不变。 -/

namespace Xinghan.Joint.FaceParity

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
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}

theorem restrict_sum (a : E.Nodup) (b : D.Nodup) (u : E ⊆ D)
    (h : ∀ e ∈ D, e ∉ E → W e.1 e.2 = 0) : total D W = total E W := by
  induction E generalizing D with
  | nil =>
    have eq : D.map (fun e => W e.1 e.2) = D.map (fun _ => (0:Int)) :=
      List.map_congr_left fun e i => h _ i (List.not_mem_nil)
    unfold total
    rw [eq]
    clear h b u eq
    induction D with
    | nil => rfl
    | cons x D ih => exact (Int.zero_add _).trans ih
  | cons e E ih =>
    have k := List.perm_cons_erase (u (show e ∈ e::E from List.mem_cons_self))
    have l := List.nodup_cons.mp (k.nodup_iff.mp b)
    have t := List.nodup_cons.mp a
    have v : E ⊆ D.erase e := by
      intro f y
      have i := k.mem_iff.mp (u (List.mem_cons_of_mem _ y))
      exact (List.mem_cons.mp i).resolve_left fun z => t.1 (z ▸ y)
    have q : ∀ f ∈ D.erase e, f ∉ E → W f.1 f.2 = 0 := by
      intro f i j
      refine h _ (k.mem_iff.mpr (List.mem_cons_of_mem _ i)) ?_
      intro g
      exact l.1 (((List.mem_cons.mp g).resolve_right j) ▸ i)
    have n := ih t.2 l.2 v q
    obtain ⟨x,y⟩ := e
    rw [Surgery.perm_total k,total_cons,total_cons,n]

theorem mixed_count (t : mixed μ x y z) : row (diff μ) (x,y,z) = 2 := by
  have v := @bit_unique (μ x) (μ y) (μ z)
  rw [row_at]
  unfold diff
  unfold mixed at t
  grind only

theorem selected_sum (m : sheet G v Y fs) (t : thin fs μ) (k : ts ⊆ fs)
    (v : realizes (cut G v) μ (selected μ ts) h) :
    total (ts.flatMap sides) (diff h) = 2 * (ts.length : Int) := by
  have e : total (ts.flatMap sides) (diff h) = total (ts.flatMap sides) (diff μ) := by
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨x,y⟩ n
    obtain ⟨z,f⟩ := side_hit (inclusion k n)
    have p := v.2 _ _ (tri_edges m.shortest.1.1 f).1
    simp only [selected,n,and_true] at p
    dsimp only [diff]
    grind only
  rw [e]
  clear v e
  induction ts with
  | nil => rfl
  | cons f s ih =>
    obtain ⟨x,y,z⟩ := f
    have j := mixed_count (t _ _ _ (show CyclicFace fs x y z from .inl (k List.mem_cons_self)))
    unfold row at j
    rw [List.flatMap_cons,total_append,j,ih (fun _ l => k (List.mem_cons_of_mem _ l)),List.length_cons]
    omega

end Xinghan.Joint.FaceParity
