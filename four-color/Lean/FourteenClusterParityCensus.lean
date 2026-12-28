import FourteenClusterParityDegree

/-! 按顶点对有向边求和。只有被取出的内点参与，因此边界点上的度与扇面数之差不会进来。 -/

namespace Xinghan.Joint.ClusterParity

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
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)

def weight (s : List V) (d : V → Int) (h : V → Bool) :=
  (s.map (fun x => if h x then d x else 0)).sum

noncomputable def mark (x : V) (h : V → Bool) (i _ : V) := if i = x then one (h i) else 0

theorem point_sum (D : List (Edge V)) (x : V) (h : V → Bool) :
    total D (mark x h) = if h x then ((outgoing D x).length : Int) else 0 := by
  induction D with
  | nil => simp [total,outgoing]
  | cons e D ih =>
    obtain ⟨i,j⟩ := e
    rw [total_cons,ih]
    by_cases k : i = x
    · subst i
      simp [mark,outgoing,one]
      split <;> omega
    simp [mark,outgoing,k]

noncomputable def slice (s : List V) (h : V → Bool) (x _ : V) :=
  if x ∈ s then one (h x) else 0

theorem sorted (d : s.Nodup) (D : List (Edge V)) (h : V → Bool) :
    total D (slice s h) = weight s (fun x => (outgoing D x).length) h := by
  induction s with
  | nil =>
    simp [slice,weight,total]
    induction D with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | cons x s ih =>
    have u := List.nodup_cons.mp d
    have k : slice (x::s) h = fun i j => mark x h i j + slice s h i j := by
      funext i j
      by_cases t : i = x
      · subst i
        simp [slice,mark,u.1]
      simp [slice,mark,t]
    rw [k,total_add,point_sum,ih u.2]
    rfl

noncomputable def degree (G : Graph V) (s : List V) (x : V) : Int :=
  (neighbors G.edge s x).length

theorem census (m : sheet G v Y fs) (a : Supports (cut G v) s) (n : ∀ i, h (Y i) = false) :
    countAt fs h = weight s (degree (cut G v) s) h := by
  have q : countAt fs h = total (fs.flatMap sides) (slice s h) := by
    unfold countAt total
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨x,y⟩ e
    obtain ⟨_,f⟩ := side_hit e
    have i := (a.2 _ _ (tri_edges m.shortest.1.1 f).1).1
    simp [slice,i]
  rw [q,sorted a.1]
  unfold weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases k : h x = true
  · have i : inside Y x := by
      intro j e
      rw [e,n] at k
      contradiction
    simp [k,degree,count_degree m a i]
  simp [k]

end Xinghan.Joint.ClusterParity
