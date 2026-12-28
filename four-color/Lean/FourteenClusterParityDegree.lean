import FourteenFaceParityResult

/-! 先按每个真实顶点归类面表中的出现位置。每个内点的出现次数恰好是它的度。 -/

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

def inside (Y : Seat → V) (x : V) := ∀ i, x ≠ Y i

noncomputable def outgoing (D : List (Edge V)) (x : V) :=
  D.filter (fun d => decide (d.1 = x))

theorem mem_out : (y,z) ∈ outgoing D x ↔ (y,z) ∈ D ∧ y = x := by simp [outgoing]

theorem inner_edge (m : sheet G v Y fs) (i : inside Y x) (e : (cut G v).edge x y) :
    (x,y) ∈ fs.flatMap sides := by
  obtain ⟨f,t,u|u⟩ := (m.edges x y).mpr e
  · exact List.mem_flatMap.mpr ⟨f,t,u⟩
  have s : (y,x) ∈ fs.flatMap sides := List.mem_flatMap.mpr ⟨f,t,u⟩
  obtain ⟨D,d⟩ := m.shortest.1.2
  have k := d.mem_iff.mp s
  apply d.mem_iff.mpr
  simp only [List.mem_append,List.mem_map] at k ⊢
  rcases k with (a|b)|c
  · have p := i .p
    have q := i .q
    have r := i .r
    have s := i .s
    have t := i .t
    simp only [border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at a
    grind only
  · exact .inr ⟨_,b,rfl⟩
  obtain ⟨⟨l,r⟩,b,k⟩ := c
  simp only [Prod.swap,Prod.mk.injEq] at k
  exact .inl (.inr (by grind only))

theorem distinct_out (x : V) (d : l.Nodup) : (l.map (fun j => (x,j))).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons h r ih =>
    have k := List.nodup_cons.mp d
    simp [ih k.2,k.1]

theorem count_degree (m : sheet G v Y fs) (a : Supports (cut G v) s) (i : inside Y x) :
    (outgoing (fs.flatMap sides) x).length = (neighbors (cut G v).edge s x).length := by
  let C := neighbors (cut G v).edge s x
  have d : (outgoing (fs.flatMap sides) x).Nodup := (SmallControl.sides_once m.wheel m.shortest).filter _
  have u : (C.map (fun j => (x,j))).Nodup := distinct_out _ (neighbors_nodup a.1 _)
  have q : (outgoing (fs.flatMap sides) x).Perm (C.map (fun j => (x,j))) := by
    apply (List.perm_ext_iff_of_nodup d u).mpr
    rintro ⟨j,k⟩
    rw [mem_out,List.mem_map]
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨l,h⟩ := side_hit r
      have e := (tri_edges m.shortest.1.1 h).1
      exact ⟨k,mem_neighbors.mpr ⟨(a.2 _ _ e).2,e⟩,rfl⟩
    rintro ⟨l,h,t⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    exact ⟨inner_edge m i (mem_neighbors.mp h).2,rfl⟩
  simpa [C] using q.length_eq

end Xinghan.Joint.ClusterParity
