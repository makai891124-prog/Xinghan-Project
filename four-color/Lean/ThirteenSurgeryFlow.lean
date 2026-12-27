import ThirteenSurgeryPeel

/-! 有向表满足五圈面条件，当且仅当面均为实际三角形，且每对端点的净边数与外圈相同。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def realFace (G : Graph V) (t : Face V) :=
  G.edge t.1 t.2.1 ∧ G.edge t.2.1 t.2.2 ∧ G.edge t.2.2 t.1

theorem rim_clean (w : Fixed.Wheel G v Y) : oriented (border Y) := by
  intro a b f g
  have d := w.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,border] at d f g
  grind only

theorem no_loop_faces (h : ∀ t ∈ fs, realFace G t) : noLoops (fs.flatMap sides) := by
  intro a b p e
  subst b
  obtain ⟨⟨i,j,k⟩,m,q⟩ := List.mem_flatMap.mp p
  obtain ⟨x,y,z⟩ := h _ m
  have i₀ : i ≠ j := fun r => G.irr _ (r ▸ x)
  have j₀ : j ≠ k := fun r => G.irr _ (r ▸ y)
  have k₀ : k ≠ i := fun r => G.irr _ (r ▸ z)
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at q
  grind only

theorem by_flow (bd : oriented (border Y)) (h : ∀ t ∈ fs, realFace G t)
    (eq : ∀ a b, flow (fs.flatMap sides) a b = flow (border Y) a b) :
    Surface G.edge Y fs :=
  ⟨h,peel (no_loop_faces h) bd eq⟩

theorem side_sum (p : Surface G.edge Y fs) (k : skew W) :
    total (fs.flatMap sides) W = total (border Y) W := by
  obtain ⟨_,l,h⟩ := p
  have rev : total (l.map Prod.swap) W = -total l W :=
    Ten.sum_opposite (fun e => W e.1 e.2) k l
  rw [perm_total h,total_append,total_append,rev]
  omega

end Xinghan.Joint.Surgery
